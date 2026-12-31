# Statement map

Numbers refer to *Polynomial-size index graphs for entropy objectives*. All Lean names are in the namespace `EntGraph`. Theorem 1, Lemma 2, Lemma 3 and both examples of Section 5 are proved in Lean. The running time in Theorem 1 is not. The [module order](lean/modules.txt), the [proof dependency checks](lean/Routes.lean.in) and the [clean transcript](evidence/clean.log) record what is checked.

## The objects in the statements

* **Forms.** `q : Fin (m+1) → Finset V →₀ ℚ` is a nonempty list of rational forms with repeated terms combined. [`form`, `least` and `best`](lean/Profiles.lean) are F_i(h), the smallest form, and R_K. `best` is a supremum, and `optima` shows that it is attained in all four families.
* **Families.** [Profiles](lean/Profiles.lean) defines the four families as in Section 1. `entropic V` is the closure of nonnegative multiples of joint entropies in bits of finite-valued random variables on a finite state space. `linear F V` is the closure of nonnegative multiples of the dimensions of projections of one subspace of a product of spaces over F. `fields V` is the closure of the union over all finite fields. `polymatroids V` is the set of increasing submodular functions that vanish on the empty set. [`ent_values`](lean/Types.lean) gives the entropy used here as the usual sum over joint values.
* **Graph rates.** [Index](lean/Index.lean) defines them for a map `G : W → Finset W` that lists the out-neighbors. `codeRate G` is the infimum of log₂ M / t over t ≥ 1 and all codes with M broadcast values and zero error. `linearRate F G` is the infimum of b / t over linear broadcasts of b symbols for messages in F^t, and `fieldRate G` is the infimum over all finite fields. `shannonRate G` is the number of vertices minus the largest total rank of a polymatroid with singleton ranks at most one in which every vertex is determined by its out-neighbors.
* **Storage values.** In [Sizes](lean/Sizes.lean) a storage problem has a finite set M of coordinates and a finite set of requests (target, known set). `setValue`, `spaceValue F` and `rankValue` are the quantities γ of Section 2, and [`fieldValue`](lean/DualSpace.lean) is the one for varying fields.
* **Input size.** [`inputBits`](lean/InputSize.lean) counts the sites, the list entries, the listed sets with their elements, and the bits of all numerators and denominators.

## Results of the paper

| Manuscript | Lean theorem | Scope |
|---|---|---|
| Theorem 1 | [`theorem_one`](lean/InputSize.lean) | Full statement except the running time. One loopless graph on vertices 0, …, n−1 and rational a, b with b > 0 give β_K(G) = a − b R_K for all four families, including every finite field F. It also has n ≤ 15B³ + 22B² + 7B + 2 for B input bits, and a and b are multiples of 2^(−B) with absolute values at most 2(15B³ + 22B² + 7B + 2) and 2^B. |
| Maximum in (1) | [`optima`](lean/InputSize.lean) | The optimum is attained in each of the four families. |
| Positive optima, after Theorem 1 | [`best_pos`, `families_scale`](lean/Statements.lean) | R_K > 0 if and only if some profile in K makes all forms strictly positive. |
| Distances, after Theorem 1 | [`distance`](lean/Statements.lean) | For a rational target on selected sets there is a list of forms for which −R_K is the least maximum absolute error over the normalized profiles in K. |
| Lemma 2 | [`twice`, `Piece.Sound.half`](lean/Halve.lean) | The inequality and the bound k + 2 + v/2. |
| Equation (7) | [`code_dual`, `rank_dual`](lean/Dual.lean), [`linear_dual`, `field_dual`](lean/DualSpace.lean) | For every finite graph. The covering argument by translates is [`cover`](lean/Cover.lean). |
| Lemma 3 | [`share_replacement`](lean/Statements.lean) | Any finite set of coordinates with s requests, at least one for each. Gives a loopless graph on m + s vertices with γ_K(G) = s − m + γ_K(old) in all four cases. |
| Constants after (8) in Section 4.1 | [`main`, `constA`, `constB`](lean/Theorem.lean) | a = 2m − 1 − k − N/2^L and b = d/2^L for the constructed graph. |
| Equation (10) | [`Compile.size_exact`](lean/InputSize.lean) | The bound with the parameters of the construction. [`nodes_card`, `jobs_card`](lean/Exact.lean) give the exact numbers of coordinates and requests. |
| Section 5, four branches | [`four_branches`](lean/Examples.lean) | A graph on 462 vertices with all four rates equal to 2397/8. |
| Section 5, non-Shannon gap | [`shannon_gap`](lean/Examples.lean) | A graph on 1867 vertices. The unrestricted rate, the linear rate over each finite field and the rate over varying fields are 37365/32. The Shannon bound is 37365/32 − 1/128. |
| Zhang–Yeung inequality | [`zhang_yeung`, `psi_eq`](lean/Copy.lean) | Proved here from two conditionally independent copies, for any four finite-valued random variables. The paper cites it. |
| Shannon certificate | [`psi_poly`, `tight_poly`](lean/Examples.lean) | Ψ ≤ 1/4 on normalized polymatroids, and the polymatroid that attains it. |

None of these theorems takes a hypothesis beyond the data in its statement.

## How the proof of Theorem 1 is organized

1. **The construction.** [Compile](lean/Compile.lean) clears denominators and computes N, L, k and the weighted lists. [Node](lean/Node.lean) names every coordinate, so freshness of payloads and helpers is a matter of different names. [Build](lean/Build.lean) assembles the [Program](lean/Program.lean) and lists its capacities as [loads](lean/Load.lean). [Receivers](lean/Receivers.lean) shows that the share replacement applies, and [Relabel](lean/Relabel.lean) turns the result into a graph on 0, …, n−1 with one receiver per vertex and no loops.
2. **Upper bound on storage.** [`Program.converse`](lean/Converse.lean) is the argument of Section 2 through the inequality for γ_K. It rests on [Halve](lean/Halve.lean), [Binary](lean/Binary.lean), [Rows](lean/Rows.lean), [Branch](lean/Branch.lean) and [Cycle](lean/Cycle.lean). [`code_bound`](lean/ValueCode.lean), [`space_bound`](lean/SpaceBound.lean) and [`rank_bound`](lean/ValueRank.lean) apply it to storage sets, subspaces and polymatroids, whose base profiles lie in the matching family.
3. **Lengths.** [Amounts](lean/Amounts.lean) and [Allocation](lean/Allocation.lean) give the lengths of Section 3. [Layout](lean/Layout.lean) and [Place](lean/Place.lean) round them and place every position of a common string on a payload of each branch.
4. **Lower bound on storage.** [Install](lean/Install.lean) adds helpers one capacity at a time. [`code_real`](lean/RealCode.lean), [`space_real`](lean/RealSpace.lean) and [`rank_real`](lean/RealRank.lean) build storage sets, subspaces and polymatroids from a base table, a base subspace or a base polymatroid.
5. **Limits.** [Types](lean/Types.lean) and [Factorial](lean/Factorial.lean) use all orders of a list with prescribed letter counts, with entropy as the limit of the logarithms of the counts. [`code_dense`](lean/ValueCode.lean), [`space_dense`](lean/ValueSpace.lean) and [`rank_dense`](lean/ValueRank.lean) show that the profiles with good realizations are dense near an optimum. The Lean proof uses closed sets where the paper takes a sequence of approximations.
6. **Shares.** [Lift](lean/Lift.lean), [LiftExact](lean/LiftExact.lean) and the modules they import treat polymatroids. [Binning](lean/Binning.lean), [Hashing](lean/Hashing.lean), [Approx](lean/Approx.lean), [ShareCode](lean/ShareCode.lean) and [LiftValue](lean/LiftValue.lean) treat unrestricted and linear codes by random bins and random linear maps.
7. **Value.** [`value_eq`, `transfer`, `main`](lean/Theorem.lean) combine both bounds with Lemma 3 and equation (7).

The modules up to `Fields` in the [module order](lean/modules.txt) are those of version 1.0.0. They state their results for a program with abstract labels, a [`Good` predicate](lean/Branch.lean) and a [`Clean` lift](lean/Bundles.lean). `Compile.program_good` and `Compile.graph_clean` prove these conditions for the construction of the paper. [Round](lean/Round.lean) and [Fields](lean/Fields.lean) are kept from version 1.0.0 and are not used by `theorem_one`.

## What still uses the paper

* **Running time.** Lean proves the size of the graph and of a and b. That the construction runs in polynomial time is a written argument. The Lean definitions are explicit but are not an algorithm with a step count.
* **The generator.** [entropy_index.py](entropy_index.py) is a separate program. Lean does not verify it. The [exact tests](tests/exact.py) check its output on specified instances. Its vertex counts for the two worked examples agree with the Lean theorems.
* **Comparisons with other work** in Sections 1 and 5, including the statements about earlier reductions.
