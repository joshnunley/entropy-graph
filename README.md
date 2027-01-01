# Polynomial-size index graphs for entropy objectives

Companion to Joshua Nunley's paper of the same title. The second version of the preprint ([Hexagon 2612.05511](https://hexagonmath.org/2612.05511)) cites tag v2.0.0, which contains complete Lean proofs of the numbered results. The first version cites v1.0.0, which left several steps to the written text.

Take finitely many rational linear forms on joint entropies. Normalize the total entropy to one and maximize the smallest form. The [generator](entropy_index.py) builds a directed loopless single-unicast index graph with broadcast rate

$$\beta_K(G)=a-b\max_{h\in K,\ h(V)=1}\min_i F_i(h).$$

The graph and positive scale are common to almost-entropic profiles, normalized linear ranks over each finite field, their varying-field closure, and the Shannon polymatroid relaxation. The graph size is polynomial in the binary description including all sites. The integer width needed for a good code may be much larger. The generator constructs the instance and affine constants. Computing the optimizer or the broadcast rate is a different problem.

## Try the four branches in Section 5

```python
from fractions import Fraction
from entropy_index import compile_forms

rows = [{1: 1}, {2: 1}, {3: 1, 1: -1}, {3: 1, 2: -1}]
board = compile_forms(2, rows)
graph = board.unicast()
assert (board.size, len(board.requests), len(graph)) == (155, 307, 462)
assert (board.intercept, board.scale) == (Fraction(1199, 4), Fraction(1, 4))
value = Fraction(1, 2)
assert board.intercept - board.scale * value == Fraction(2397, 8)
print(len(graph), board.intercept - board.scale * value)
```

The four forms are the two singleton values and their complements in total rank one. The smaller of a number and its complement is at most one half. Two independent equal pieces attain the bound in every family. Vertices are numbered from zero. Receiver `i` knows exactly the messages in `graph[i]` and wants its own message. Mains precede shares.

Use a positive integer site count and a nonempty list or tuple of dictionaries. Bit `j` of an integer key selects site `j`, numbered from zero. Use plain integers or Python `Fraction` values. Combine repeated terms before forming a dictionary. Empty rows are valid. Empty-set terms contribute zero, though their denominators can enter the common multiple. The fields `denominator`, `length`, `shift` and `baseline` are $d,L,N,k$. The intermediate `requests` list consists of a target and a tuple of known coordinates. `gates` records the unit and halving trace, and `branches` contains the payload lists.

## Reproduce the checks

With Python 3.12, Git, Bash and the specified Lean toolchain available, run from this directory

```sh
python3 -B verify.py
```

This verifies source digests, runs exact checks, obtains pinned dependencies if absent, compiles the Lean sources, inspects key proof dependencies and replays the modules through the kernel checker. See [setup and evidence](VERIFY.md) for requirements, an offline option and shorter audit modes.

## What is proved in Lean

[Theorem 1](lean/InputSize.lean) is proved for all four families with an explicit cubic bound on the graph size, [Lemma 3](lean/Statements.lean) for all four kinds of codes, and both [examples of Section 5](lean/Examples.lean) with their exact numbers of vertices and rates. This includes the Zhang–Yeung inequality and the gap of exactly 1/128. The proofs use only Lean's three standard axioms and take no unproved hypotheses. The running time of the construction remains a written argument, and Lean does not verify the Python program. The [statement map](PROOFS.md) lists every result with its Lean name and scope.

OpenAI Codex developed the mathematics, the generator and the manuscript under the author's direction. Claude (Anthropic) formalized Theorem 1, Lemma 3 for codes and the examples of Section 5 in Lean (42 of 76 modules), working from written proofs by OpenAI Codex, which also wrote the remaining modules. The Zhang–Yeung inequality, which the paper cites, is proved there by the known copy argument.

The closest construction is [anadim, §6.7 at revision afdd40a](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/index-coding/manuscript/paper.tex#L3267-L3379). It already shares costs by parity and treats the field models simultaneously. The binary coefficient construction here gives polynomial size with an exact four-family identity on the unit-total section.
