# A Polynomial-Time 5/6-EPMMS Algorithm and Improved Simultaneous PMMS–EFX Guarantees

**Yuanhongde Wang** · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · cs.GT · December 7, 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24930288.svg)](https://doi.org/10.5281/zenodo.24930288)

[Read the paper](paper/main.pdf) · [End-to-end Lean 4 audit](lean/END_TO_END_AUDIT.md) · [Lean 4 proof](lean/EndToEnd.lean) · [Build and verification record](BUILD_STATUS.txt) · [Citation metadata](CITATION.cff)

> **End-to-End Lean 4.33.1 + Mathlib Verification:** [EndToEnd.lean](lean/EndToEnd.lean) (`1,745` lines, `74` theorems + `10` algorithm defs) formalizes finite additive valuations, complete allocations, `PMMS`, `EPMMS`, `EpistemicEFX`, and the constructive allocation algorithm, proving **all 7 numbered results** (Theorems 1–6 across $\beta \in [14/15, 1]$ plus Theorem 7 exact 13-good unique optimum $333691/334720$ pruning certificate) with `-DwarningAsError=true`, zero `sorry`, and standard axioms only. See [END_TO_END_AUDIT.md](lean/END_TO_END_AUDIT.md) and [end_to_end_verification.log](lean/end_to_end_verification.log).

For indivisible goods with nonnegative additive values, the algorithm constructs a 5/6-EPMMS allocation in polynomial time. Each agent receives a partition of the goods that certifies every comparison for both EPMMS and epistemic EFX. This improves the existence bound of 2(√2 − 1).

Under identical rankings the algorithm gives 4/(2 + 3β)-PMMS and β-EFX for every β from 14/15 through 1. The table lists the achieved factors in PMMS, EFX order. The ordering reduction transfers each pair to general additive EPMMS and epistemic EFX. [Feldman and Nissan’s comparison theorem](https://arxiv.org/html/2612.06515v1#S4)

| PMMS | EFX | Comparison |
|---|---|---|
| 5/6 | 14/15 | Highest PMMS factor on this curve. Its EFX factor is below the earlier 0.9436. |
| 80/97 | 19/20 | Both coordinates exceed the earlier pair of approximately (0.8091, 0.9436). |
| 4/5 | 1 | Exact EFX endpoint shared by both curves. |

For three agents with a common strict ranking, a 13-good integer instance has optimum **333691/334720**. Full enumeration of the 1,594,323 labeled allocations gives one maximizer. The same verifier finds optimum 31873/31874 for Feldman and Nissan’s 15-good instance. [Exact results](scripts/results.txt)

## Return an allocation and its certificates

From the repository root, pass rows of singleton values to the reference implementation. The allocation and certificate routines use exact comparisons when the input consists of integers or Python fractions. Use a `Fraction` for a nonintegral β. The implementation uses zero-based agent and good indices.

```sh
OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=scripts python3 - <<'PY'
from fractions import Fraction
from ordered_algorithm import epistemic_allocation

rows = [[1, 2, 8, 9, 5], [1, 10, 4, 6, 2], [2, 10, 4, 6, 3]]
allocation, certificates = epistemic_allocation(rows, Fraction(14, 15))
print(allocation)       # [[3], [1, 0], [2, 4]]
print(certificates[2])  # [[1], [3, 0], [2, 4]]
PY
```

`certificates[i][i]` is agent `i`’s actual bundle. Each remaining entry in `certificates[i]` is a rival bundle in her witnessing partition. For already ordered rows, `ordered_allocation(rows, beta)` returns the simultaneous PMMS–EFX allocation directly. Both entry points are in the [algorithm module](scripts/ordered_algorithm.py).

## Reproduce the exact computations

Run these commands in Bash with Python 3 and a C++17 compiler. The verification suite uses their standard libraries, sets `OPENBLAS_NUM_THREADS=1` and removes its temporary binaries. Set `CXX` to select another C++17 compiler.

```sh
mkdir -p .build
./scripts/reproduce.sh > .build/results.txt
diff -u scripts/results.txt .build/results.txt
```

- [Algorithm checks](scripts/check_algorithm.py) recompute two-way shares by subset sums for the ordered profiles, the returned certificates and the five-good worked example.
- [Instance verifier](scripts/verify_instances.cpp) contains all integer matrices. It maximizes the minimum directed ratio using submask enumeration and integer cross-products. Bit 0 in an output mask denotes good 1 in the paper.
- [Three-type search](scripts/finite_search.cpp) checks exact PMMS feasibility on the specified finite library. [Six-agent check](scripts/check_published_bound.py) verifies the earlier two-type bound in the quadratic field of √79.

## Check the Lean lemmas

The [Lean development](lean/EpmmsFairAllocation.lean) formalizes factor comparisons, threshold bounds, cut estimates and the scalar step in the certificate transfer. The manuscript proves the graph invariants, the combinatorial cut cases and the ordering reduction. Each theorem has an axiom report in the [verifier output](lean/verification.log).

With the prebuilt mathlib environment used for this build, run from the repository root.

```sh
mkdir -p .build
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/EpmmsFairAllocation.lean > .build/lean.log
diff -u lean/verification.log .build/lean.log
```

For a separate checkout with Elan, the root Lake configuration pins Lean 4.33.1 and the matching mathlib revision. Fetch the dependencies and run the same proofs locally.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake update
lake exe cache get
lake env lean lean/EpmmsFairAllocation.lean
```

## Build the paper

The PDF figure is included, so rebuilding the paper requires only pdfLaTeX, BibTeX and the TeX packages imported in the source.

```sh
cd paper
pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

To regenerate the figure with Matplotlib, run `OPENBLAS_NUM_THREADS=1 python3 scripts/plot_tradeoff.py` from the repository root. The plotted curves use the exact formulas stated in the [manuscript source](paper/main.tex).

## License and citation

The manuscript and figure under `paper/` are © 2026 Yuanhongde Wang, licensed under [CC BY 4.0](paper/LICENSE). The implementation, formalization and verification code use the [MIT license](LICENSE). The preferred citation is the preprint in [CITATION.cff](CITATION.cff) (Zenodo DOI: [`10.5281/zenodo.24930288`](https://doi.org/10.5281/zenodo.24930288)). Zenodo deposit metadata and the correspondence draft are local files. [Deposit metadata](.zenodo.json) · [Draft to Michal Feldman and Yael Nissan](docs/author_email_draft.md)
