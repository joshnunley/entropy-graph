"""Compile a finite list of rational entropy forms to one directed index graph.

See README.md and PROOFS.md. Each form maps integer column masks to coefficients.
compile_forms(n, forms) accepts a nonempty list on n>0 variables. The graph's
limiting broadcast rate is intercept - scale * max_{h(V)=1} min_i form_i(h).
No optimizer or finite-attainment oracle is built into this reduction.
"""
from dataclasses import dataclass, field
from fractions import Fraction
from math import lcm


@dataclass
class Board:
    n: int
    size: int = 0
    requests: list = field(default_factory=list)
    gates: list = field(default_factory=list)
    branches: list = field(default_factory=list)
    intercept: Fraction = Fraction()
    scale: Fraction = Fraction()
    joint: tuple = ()
    denominator: int = 1
    length: int = 1
    shift: int = 0
    baseline: int = 1

    def fresh(self, width):
        first = self.size
        self.size += width
        return tuple(range(first, self.size))

    def recover(self, positions, given):
        self.requests.extend((i, given) for i in positions)

    def capacity(self, data, width=1, side=()):
        """New helper is determined by data and side. Recover data from helper and side."""
        helper = self.fresh(width)
        self.recover(helper, data + side)
        self.recover(data, helper + side)
        return helper

    def vertex_sets(self, mask):
        return tuple(i for i in range(self.n) if mask >> i & 1)

    def primitive(self, a=0, b=0):
        token = self.fresh(1)
        helper = self.capacity(token + self.vertex_sets(a), side=self.vertex_sets(b))
        self.gates.append(('unit', token, a, b, helper))
        return token

    def halve(self, payload, offset):
        y, z, w = self.fresh(3)
        checks = (self.capacity(payload + (y, z), offset + 2),
                  self.capacity((y, w)), self.capacity((z, w)))
        self.gates.append(('half', payload, offset, (y, z, w), checks))
        return payload + (y, z, w)

    def unicast(self):
        """AN (2b). The returned tuple lists known vertices at each receiver."""
        mains = [[] for _ in range(self.size)]
        for share, (i, _) in enumerate(self.requests, self.size):
            mains[i].append(share)
        if any(not s for s in mains):
            raise ValueError("undemanded coordinate")
        shares = [tuple(j for j in mains[i] if j != share) + known
                  for share, (i, known) in enumerate(self.requests, self.size)]
        return tuple(map(tuple, mains)) + tuple(shares)


def compile_forms(n, forms):
    """Use plain integer masks, and integer or Fraction coefficients.

    The common denominator may include a supplied empty-set term. It
    multiplies every retained row, even if that term has no effect on h.
    """
    if type(n) is not int or n < 1 or not isinstance(forms, (tuple, list)) or not forms:
        raise ValueError("need variables and a nonempty list of forms")
    if any(not isinstance(row, dict) for row in forms):
        raise TypeError("each form must be a dictionary")
    if any(type(v) not in (int, Fraction) for row in forms for v in row.values()):
        raise TypeError("use integer or Fraction coefficients")
    full = (1 << n) - 1
    if any(type(a) is not int or not 0 <= a <= full for row in forms for a in row):
        raise ValueError("invalid column mask")
    den = lcm(*(Fraction(v).denominator for row in forms for v in row.values()))
    rows = [{a: int(den * Fraction(v)) for a, v in row.items() if a and v} for row in forms]
    length = max(1, max(sum(abs(v) for v in row.values()) for row in rows).bit_length())
    shift = max(sum(-v for v in row.values() if v < 0) for row in rows)
    board = Board(n, denominator=den, length=length, shift=shift)
    base = board.fresh(n)
    board.joint = board.capacity(base)
    macros = []
    for row in rows:
        terms = [(abs(v), full ^ a, a) if v > 0 else (-v, a, 0) for a, v in row.items()]
        bonus = shift - sum(-v for v in row.values() if v < 0)
        if bonus:
            terms.append((bonus, 0, 0))
        macros.append(terms)
    # The additional unit keeps every branch nonempty.
    baseline = 1 + max(len(ts) for ts in macros) * 2 * length
    board.baseline = baseline
    for terms in macros:
        branch = ()
        for weight, a, b in terms:
            part = ()
            for j in range(length):
                if (weight >> j) & 1:
                    part += board.primitive(a, b)
                part = board.halve(part, 2 * j)
            branch += part
        for _ in range(baseline - len(terms) * 2 * length):
            branch += board.primitive()
        board.branches.append(branch)
    if len(board.branches) > 1:
        for j, part in enumerate(board.branches):
            board.recover(part, board.branches[j - 1])
    board.intercept = 2 * board.size - 1 - baseline - Fraction(shift, 1 << length)
    board.scale = Fraction(den, 1 << length)
    return board
