"""Independent checks of instances, request semantics and §5 arithmetic.

Run via python3 -B verify.py tests. All arithmetic here is exact.
"""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from entropy_index import compile_forms
import witness

if not __debug__:
    raise SystemExit("Assertions are required. Unset PYTHONOPTIMIZE.")


def shape(n, rows, board, adjacency=None):
    """Infer expected gates from weights. Rebuild requests from the gate trace."""
    den = lcm(*(Q(v).denominator for row in rows for v in row.values()))
    full = (1 << n) - 1
    rows = [{a: int(v * den) for a, v in row.items() if a and v} for row in rows]
    L = 1
    while any(sum(map(abs, row.values())) >= 2**L for row in rows):
        L += 1
    debt = [sum(abs(v) for v in row.values() if v < 0) for row in rows]
    N = max(debt)
    counts = [len(row) + int(d < N) for row, d in zip(rows, debt)]
    k = 1 + 2 * L * max(counts)
    m, s = board.size, len(board.requests)
    assert board.n == n and (board.length, board.denominator, board.shift, board.baseline) == (L, den, N, k)
    assert board.intercept == 2 * m - 1 - k - Q(N, 2**L)
    assert board.scale == Q(den, 2**L)
    assert m + s <= 2*(n+1) + sum(counts)*L*(n+4*L+22) + 5*len(rows)*k

    fresh = set(range(n))
    want = []

    def take(ids, width):
        assert len(ids) == len(set(ids)) == width and fresh.isdisjoint(ids)
        fresh.update(ids)

    def recover(data, side):
        assert set(data).isdisjoint(side)
        assert len(set(side)) == len(side)
        want.extend((i, frozenset(side)) for i in data)

    def bind(data, helpers, width=1, given=()):
        take(helpers, width)
        recover(data, given + helpers)
        recover(helpers, given + data)

    def cols(a):
        return tuple(i for i in range(n) if a & (1 << i))

    bind(tuple(range(n)), board.joint)
    steps = iter(board.gates)

    def unit(a=0, b=0):
        op, payload, u, v, helper = next(steps)
        assert (op, u, v) == ('unit', a, b)
        take(payload, 1)
        bind(payload + cols(a), helper, given=cols(b))
        return payload

    branches = []
    m0, s0 = n+1, n+1
    for row, d, r in zip(rows, debt, counts):
        branch = ()
        # Repeated integer division, including high zero bits.
        if d < N:
            row[0] = d - N
        for mask, v in row.items():
            a, b = (mask, 0) if v < 0 else (full - mask, mask)
            x, part, bits = abs(v), (), []
            for j in range(L):
                x, bit = divmod(x, 2)
                bits.append(bit)
                if bit:
                    part += unit(a, b)
                op, old, offset, new, checks = next(steps)
                assert (op, old, offset) == ('half', part, 2*j)
                take(new, 3)
                y, z, w = new
                wide, left, right = checks
                bind(part + (y, z), wide, 2*j+2)
                bind((y, w), left)
                bind((z, w), right)
                part += new
            assert x == 0
            # Direct counts from the bits, including each use of an old payload.
            m0 += L*(L+6) + 2*sum(bits)
            s0 += 5*L*(L-1)//2 + 10*L + (a.bit_count()+2)*sum(bits)
            s0 += sum((L-j)*b for j, b in enumerate(bits))
            branch += part
        pad = k - 2*L*r
        assert pad >= 1
        for _ in range(pad):
            branch += unit()
        m0 += 2*pad
        s0 += 2*pad + (len(branch) if len(rows) > 1 else 0)
        branches.append(branch)
    assert (m, s) == (m0, s0)
    assert next(steps, None) is None and branches == board.branches and fresh == set(range(m))
    if len(rows) > 1:
        for before, after in zip(branches[-1:]+branches[:-1], branches):
            recover(after, before)
    actual = [(i, frozenset(side)) for i, side in board.requests]
    assert Counter(actual) == Counter(want) and len(set(want)) == len(want)
    assert all(len(set(B)) == len(B) for i, B in board.requests)
    # Invert the output incidence relation to check each lifted receiver.
    g = board.unicast() if adjacency is None else adjacency
    assert len(g) == m + s
    assert all(set(B) and len(B) == len(set(B)) and i not in B for i, B in enumerate(g))
    bundles = [set() for _ in range(m)]
    for a, (i, _) in enumerate(actual, m):
        bundles[i].add(a)
    assert list(map(set, g[:m])) == bundles
    for a, (i, side) in enumerate(actual, m):
        assert set(g[a]) == (bundles[i] - {a}) | side


def example():
    a, b, c, d = 1, 2, 4, 8

    def values(h):
        def I(i, j, k=0):
            return h[i|k]+h[j|k]-h[k]-h[i|j|k]
        psi = 2*I(a,b)-I(c,d)-I(c,a|b)-3*I(a,b,c)-I(a,b,d)
        rhs = sum(h[15]-h[15-x] for x in (a,b,c,d))
        rhs += 5*(I(a,b,c)+I(a,c,b)+I(b,c,a))
        rhs += I(a,b,d)+I(a,d,b)+I(b,d,a)+3*I(a,b,c|d)
        rhs += I(c,d)+2*(I(c,d,a)+I(c,d,b))
        assert rhs == h[15]-4*psi
        return psi

    # Equality of forms follows by evaluation on the whole coordinate basis.
    vector = [values([int(j == i) for j in range(16)]) for i in range(1, 16)]
    assert vector == [2, 2, -3, 1, -3, -3, 4, 0, -1, -1, 1, 1, 0, 0, 0]
    zy = {i: v for i, v in enumerate(vector, 1) if v}
    h = [0 if i == 0 else 4 if i == 12 else min(4, 1+i.bit_count()) for i in range(16)]
    for x, y in product(range(16), repeat=2):
        assert h[x] <= h[x|y] and h[x|y]+h[x&y] <= h[x]+h[y]
    assert values(h) == 1 and values([i.bit_count() for i in range(16)]) == 0
    forms = [{1:1}, {2:1}, {3:1, 1:-1}, {3:1, 2:-1}]
    for n, rows, R, m, s, rate in [
        (2, forms, Q(1,2), 155, 307, Q(2397,8)),
        (1, [{}], 0, 4, 4, 6), (1, [{},{}], 0, 6, 8, 10),
        (1, [{1:-1}], -1, 13, 18, 22), (4, [zy], 0, 640, 1227, Q(37365,32))
    ]:
        g = compile_forms(n, rows)
        shape(n, rows, g)
        assert (g.size, len(g.requests)) == (m, s)
        assert g.intercept-g.scale*R == rate
        print("Sites", n, "branches", len(rows), "m", m, "s", s, "affine at", R, "=", rate)
    assert g.scale == Q(1,32) and g.intercept-g.scale/4 == Q(149459,128)
    print("Zhang-Yeung example. 15 basis coefficients, 256 ordered pairs, gap 1/128.")


def damage():
    def reject(f, expected):
        try:
            f()
        except expected:
            return
        raise AssertionError("bad data accepted")
    for n, rows in [(0, [{}]), (1, []), (True, [{}]), (1, [[]]), (2, [{-1:1}]),
                    (1, [{2:1}]), (1, [{True:1}]), (1, [{1:True}]), (1, [{1:0.5}])]:
        reject(lambda: compile_forms(n, rows), (TypeError, ValueError))
    rows = [{1:1}, {2:-3}]
    b = compile_forms(2, rows)
    for field in ('scale', 'intercept', 'shift'):
        g = deepcopy(b)
        setattr(g, field, getattr(g, field) + 1)
        reject(lambda: shape(2, rows, g), AssertionError)
    g = deepcopy(b)
    g.requests.pop()
    reject(lambda: shape(2, rows, g), AssertionError)
    g = deepcopy(b)
    g.gates[0], g.gates[1] = g.gates[1], g.gates[0]
    reject(lambda: shape(2, rows, g), AssertionError)
    graph = list(b.unicast())
    graph[0] += (0,)
    reject(lambda: shape(2, rows, b, graph), AssertionError)
    graph = list(b.unicast())
    index = next(j for j in range(b.size, len(graph)) if len(graph[j]) > 1)
    graph[index] = graph[index][1:]
    reject(lambda: shape(2, rows, b, graph), AssertionError)
    print("Rejected 9 input errors and 7 corruptions of parameters, trace or graph.")


if __name__ == "__main__":
    example()
    options = [0, 1, -1, Q(1,2), -2]
    for x, y, z, t in product(options, repeat=4):
        rows = [{1:x, 3:y}, {2:z, 3:t}]
        shape(2, rows, compile_forms(2, rows))
    print("All 625 two-row templates passed.")
    rows = [{1: Q(2,3), 3:Q(-1,5)}, {2:Q(1,2)}, {}, {0:Q(1,7)}]
    shape(2, rows, compile_forms(2, rows))
    witness.witness(2, [{1:Q(1,3)}, {3:Q(-1,2)}], [1, 3], False)
    witness.main()
    damage()
    print("Exact diagnostics passed.")
