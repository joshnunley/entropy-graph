# Replay and evidence

Run all commands from the companion root. The default verification uses Python 3.12 with the standard library, Bash, a POSIX shell environment with `mktemp`, `grep`, `cmp` and `tee`, Git and elan providing Lean 4.33.1. Keep assertions enabled. A first run with no Lake packages requires network access and storage for mathlib.

```sh
python3 -B verify.py
```

The [toolchain](lean/lean-toolchain) is checked against Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The [manifest](lean/lake-manifest.json) pins nine Git dependencies, including mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. When packages are absent, the driver uses `lake exe cache get` under `lean/`. Alternatively set `MATHLIB_PACKAGES` to an absolute path to nine existing, compiled, clean package checkouts at the specified revisions. A prepared environment needs no further downloads. A wrong dependency HEAD or Lean build fails the check. Lake's online bootstrap was outside the recorded run.

## What runs

1. [verify.py](verify.py) checks the [89-file source inventory](evidence/sources.sha256), module order, explicit import list and declaration-report inventory. It clears inherited `LEAN_PATH` before the proof check.
2. [Exact tests](tests/exact.py) evaluate the certificate on every nonempty-mask basis vector and check the four-site table on all 256 ordered pairs. No optimizer is used. They reconstruct capacity requests from the trace and the lifted graph from its pre-lift incidence. Separate bit sums count positions and requests. They include the two worked examples, zeros, a negative optimum, non-dyadic coefficients and all 625 choices in a specified two-row grid. Nine malformed inputs and seven modified records must be rejected.
3. [Witness checks](tests/witness.py) encode joint sets of independent bits, test the recovery equations and, on small cases, check ranks by binary elimination on the actual shares. The seeded run reports 165 assignments, 74,702 old requests and 12 additional lifted cases. The driver also checks a non-dyadic instance. The 8-, 16-, 32- and 64-bit tests measure size without allocating exponential code widths. These are finite diagnostics of the generator, separate from the universal proof.
4. [check.sh](lean/check.sh) verifies [dependency HEADs](lean/dependencies.py), compiles the [76 modules](lean/modules.txt) in a fresh temporary directory with warnings fatal, calls the [dependency diagnostic](lean/Routes.lean.in), and replays each resulting module with the corresponding `leanchecker`. It requires a matching kernel transcript for each module. Set `CHECK_JOBS` to compile and replay several modules at once. Imported mathlib and Lean components are trusted inputs.
5. [Report inspection](lean/inspect_reports.py) matches each named report to its declaration and permits only `propext`, `Classical.choice` and `Quot.sound`. The driver independently inspects the combined transcript and rejects damaged reports with a forbidden dependency, wrong name, omission or duplication. It checks source digests again. The expected last line is `Fresh Lean and exact checks passed.`

The route test traverses constants in project declaration bodies, including opaque proofs, for 22 selected roots. It checks required and excluded paths, such as the path from `Program.lower` to the halving proof and the absence of a route from `Program.upper` to the converse. It does not establish theorem applicability. Use the [statement map](PROOFS.md) to compare the statements with the paper.

## Shorter checks

```sh
python3 -B verify.py tests
python3 -B verify.py records
```

The first command repeats the exact Python tests with the source inventory. The second checks the [record inventory](evidence/records.sha256) and audits the [archived clean transcript](evidence/clean.log) without invoking Lean or rerunning examples. Both work without network access. Checksums detect mismatched files relative to the manifest. The Git commit provides the independent identity to pin.

## Recorded environment

The archived replay used an allocated Indiana University Quartz compute node, Python 3.12 and Linux x86-64, with `CHECK_JOBS=7`. The run used a prepopulated read-only dependency cache and node-local copies of compiler and package binaries for I/O. [Mirror check](evidence/mirror.py) and [environment record](evidence/mirror.log) document the byte comparison of copied files with the provisioned binaries. This compares the two environments and does not rebuild the external dependencies from source. For a normal run leave `LEAN_BIN` and `LEAN_BINARY_MIRROR` unset. These optional overrides exist solely for a separately checked offline installation. The mirror script records how the cluster copy was checked and is unnecessary for the default run.
