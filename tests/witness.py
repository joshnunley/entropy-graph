"""Independent finite witnesses for the rational-form index reduction.

A bit mask at a coordinate means that it stores the listed independent bits.
This checks the groupcast dependencies directly. For small templates the
actual XOR lift is checked by a second binary span calculation.
"""
from fractions import Fraction
from random import Random
from entropy_index import compile_forms


def combine(values):
    mask = 0
    for v in values:
        mask |= v
    return mask


def span(vectors):
    basis = {}
    for v in vectors:
        while v:
            lead = v.bit_length()
            if lead not in basis:
                basis[lead] = v
                break
            v ^= basis[lead]
    return basis


def check_lift(board, masks, width):
    known = board.unicast()
    assert all(i not in adj and len(set(adj)) == len(adj) for i, adj in enumerate(known))
    bits = combine(masks)
    assert bits == (1 << bits.bit_length()) - 1
    offset = bits.bit_length()
    values = [None] * len(known)
    for i, mask in enumerate(masks):
        root = [1 << j for j in range(mask.bit_length()) if (mask >> j) & 1]
        root += [0] * (width - len(root))
        values[i] = root
        last = root.copy()
        for share in known[i][:-1]:
            extra = [1 << (offset + k) for k in range(width)]
            offset += width
            values[share] = extra
            last = [x ^ y for x, y in zip(last, extra)]
        values[known[i][-1]] = last
    assert len(span(v for row in values for v in row)) == offset
    assert offset == bits.bit_count() + (len(board.requests) - board.size) * width
    for i, adj in enumerate(known):
        inputs = [v for j in adj for v in values[j]]
        assert len(span(inputs)) == len(span(inputs + values[i]))


def witness(n, forms, base, lift):
    b = compile_forms(n, forms)
    # A common scaling of a small entropic input to avoid indivisible widths.
    block = combine(base).bit_length()
    assert combine(base) == (1 << block) - 1
    levels = max((g[2] // 2 + 1 for g in b.gates if g[0] == 'half'), default=0)
    width = block * (1 << levels)
    masks = [0] * b.size
    for i, value in enumerate(base):
        masks[i] = sum(value << (block * j) for j in range(1 << levels))
    def obs(ids):
        return combine(masks[i] for i in ids)

    def fill(ids, mask):
        assert mask.bit_count() <= width * len(ids)
        for i in ids:
            # Store at most width bits per coordinate without changing their names.
            if mask.bit_count() <= width:
                masks[i], mask = mask, 0
            else:
                chosen = 0
                while chosen.bit_count() < width:
                    v = mask & -mask
                    chosen |= v
                    mask -= v
                masks[i] = chosen
        assert not mask

    fill(b.joint, obs(range(n)))
    lengths = []
    location = {i: s for s, part in enumerate(b.branches) for i in part}
    used = [0] * len(forms)

    def free(i, bits):
        assert 0 <= bits <= width
        s = location[i]
        masks[i] = ((1 << bits) - 1) << (width + used[s])
        used[s] += bits

    for mode, *data in b.gates:
        if mode == 'unit':
            (i,), a, side, helper = data
            needed = obs(b.vertex_sets(a)) & ~obs(b.vertex_sets(side))
            free(i, width - needed.bit_count())
            fill(helper, masks[i] | needed)
        else:
            part, k, (y, z, w), checks = data
            left = (k + 2) * width - obs(part).bit_count()
            assert left % 2 == 0
            free(y, left // 2)
            free(z, left // 2)
            free(w, width - left // 2)
            for helper, group in zip(checks, [part + (y, z), (y, w), (z, w)]):
                fill(helper, obs(group))
    for part in b.branches:
        lengths.append(obs(part).bit_count())
    assert lengths == used
    common = min(used)
    masks = [x & ((1 << (width + common)) - 1) for x in masks]
    assert all(m.bit_count() <= width for m in masks)
    assert all(obs(part).bit_count() == common for part in b.branches)
    assert set(range(b.size)) == {i for i, adj in b.requests}
    for i, adj in b.requests:
        assert i not in adj and len(set(adj)) == len(adj)
        assert not (masks[i] & ~obs(adj))
    score = min(sum(v * Fraction(obs(b.vertex_sets(a)).bit_count(), width)
                    for a, v in row.items()) for row in forms)
    assert 2 * b.size - Fraction(obs(range(b.size)).bit_count(), width) == b.intercept - b.scale * score
    if lift:
        check_lift(b, masks, width)
    return b.size, len(b.requests)


def main():
    rng = Random(444)
    tests = lifts = queries = 0
    for n in [1, 2, 3]:
        for _ in range(55):
            base = [rng.randrange(8) for i in range(n)]
            base[0] |= 7 ^ combine(base)
            base[0] |= 1
            forms = []
            for _ in range(rng.randint(1, 5)):
                row = {rng.randrange(1 << n): Fraction(rng.randint(-4, 4), 1 << rng.randrange(3))
                       for _ in range(rng.randint(0, 4))}
                forms.append(row)
            size, count = witness(n, forms, base, False)
            tests += 1
            queries += count
    for forms in ([{}], [{1: 1}], [{1: -1}, {2: 1}], [{1: 1}, {2: 1}, {3: -1}]):
        for base in [[1, 0], [1, 1], [1, 2]]:
            witness(2, forms, base, True)
            lifts += 1
    print("groupcast bit assignments", tests, "request validations", queries, "XOR graph rank checks", lifts)
    # Size only. Never allocate the common alphabet or a table at this scale.
    for length in (8, 16, 32, 64):
        b = compile_forms(3, [{7: (1 << length) - 1}, {2: -3}, {5: 1}])
        assert len(b.gates) <= 24 * length
        assert b.size <= 40 * (length + 1)**2
        assert len(b.requests) <= 100 * (length + 1)**2
        print("input bits", length, "coordinates", b.size, "requests", len(b.requests),
              "unicast vertices", b.size + len(b.requests))


if __name__ == '__main__':
    main()
