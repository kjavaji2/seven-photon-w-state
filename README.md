# Seven single photons for an exact heralded W state

Karan Javaji · Boni · [ORCID 0009-0007-0694-5602](https://orcid.org/0009-0007-0694-5602)

[Preprint and files](https://doi.org/10.5281/zenodo.25620820) · Version 1.0 · 25 December 2026 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

AI assisted with the mathematical argument, formal proofs, code, verification and writing.

[Manuscript source](seven-photons.tex) · [Lower bound and coefficient definition](WMinimum.lean) · [Replay](check.sh)

The target has three dual-rail qubits. Each occupied input holds one indistinguishable photon. A fixed passive network may use any number of vacuum modes. The branch fixes all photon counts outside the six signals. All three photons remain available. Filtering on the signals to select the qubit sector would change the question.

## What the kernel checks

* `WMin.seven_le` excludes every complex array of fewer than seven factors satisfying the exact polar identity. It includes arbitrary linear signal forms and repeated detector rows. Each count supplies one row. Zero-count modes disappear.
* Open `Exact`, `form`, `coeff`, `per` and `W` to audit the specification. In Lean, coordinates 0–2 are x and 3–5 are y. The paper indexes rails from 1.
* The optical reduction and multi-pattern argument are written proofs. Sufficiency follows from the published seven-photon case of [Chin, Karczewski and Kim](https://doi.org/10.22331/q-2024-12-18-1572), Section 4.2 and Appendix C. These steps are outside the Lean proof.

The proof does not assume that an interferometer has full rank on the signal rails. Injectivity follows from the polar identity. `WPolar` classifies the resulting basis. `WFrame` records the identities and `WMinimum` derives them from the permanent. `WCases` handles all arrangements. `WSingle` and `WSPair` exclude the three-pure-direction case. `WDouble` and `WDPair` handle every repeated rail in one argument. `WBasic` contains common linear algebra.

## Replay

Use Lean 4.8.0 and Mathlib v4.8.0, commit `b5eba595428809e96f3ed113bc7ba776c5f801ac`. An existing matching checkout and cache suffice. With Git, Bash and elan, start in this directory and use a fresh destination for Mathlib.

```sh
proof_dir="$PWD"
git clone --depth 1 --branch v4.8.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4-w
cd ../mathlib4-w
test "$(git rev-parse HEAD)" = b5eba595428809e96f3ed113bc7ba776c5f801ac
lake exe cache get Mathlib/LinearAlgebra/FiniteDimensional.lean Mathlib/LinearAlgebra/StdBasis.lean Mathlib/Data/Complex/Basic.lean Mathlib/Tactic/{Ring,FieldSimp,LinearCombination,FinCases,Linarith}.lean
lake env bash "$proof_dir/check.sh"
cd "$proof_dir"
python3 -B cross_check.py
tectonic seven-photons.tex
```

The shell check compiles the nine source files in a fresh temporary directory, removes its build products and checks the printed axiom lists. It expects only `propext`, `Classical.choice` and `Quot.sound`. The independent standard-library Python control expands products with integer coefficients and checks 96 six-input examples including bunched counts. It provides finite tests and cannot replace the complex-field theorem.

The verification recorded on 25 December used the Mathlib release source and manifest-pinned dependency archives, cached compiled imports, and Lean with a corresponding explicit library path. The command above uses Lake to supply that environment. The preprint is accompanied by a verification transcript and checksums.
