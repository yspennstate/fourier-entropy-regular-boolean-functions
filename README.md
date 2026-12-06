# Fourier entropy of regular Boolean functions and their Boolean combinations

Yitzchak Shmalo

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · DOI [10.5281/zenodo.24880464](https://doi.org/10.5281/zenodo.24880464)

For a regular Boolean function $f$ (a class that contains every linear threshold function) the paper proves

$$\mathcal H(f)\le 6.9103\,D(f),\qquad D(f)=\sum_i\min\{\mathrm{Inf}_i(f),\,1-\mathrm{Inf}_i(f)\},$$

where $\mathcal H(f)$ is the Fourier entropy. The constant improves the earlier bound below $8.937$ for the same class. For balanced regular $f$ it proves $\mathcal H(f)\le 4.9103\,I(f)$, and $\mathcal H(f)\le 4.9103\,D(f)$ when moreover every influence is at most $1/2$. The paper also proves the sharp inequality $W\log_2(1/W)\le 2J(f)$ for unate functions and the bound $2(d-1)D(f)$ for parity decision trees of depth $d$. For Boolean combinations of $m$ regular functions it proves $(8.9083+\tfrac{17}{5}\log_2 m)\,I(f)$ and $(9.0782+\tfrac{22}{5}\log_2 m)\,D(f)$.

## Computations

| file | what it checks | log |
|---|---|---|
| `audit/check.py` | exact rational identities, the constants, exhaustive checks of the inequalities on small cubes, the noise inequality on all 7,773 nonempty antichains in dimensions one to five at fifteen noise values (and, in each dimension six to ten, every level and 100 random maximal antichains), and named families | `audit/finite_checks_run.log`, `audit/checks.json`, `audit/families.json` |
| `audit/antichain_flow.py` | integer max-flow optimizations over antichains in exact arithmetic (a consistency check of the cited weighted LYM inequality; no step of the proofs uses it) | `audit/antichain_flow_run.log` |
| `audit/identities.py` | the weight identity on subsets, the Mehler cases and the sharpness of AND | `audit/identities_run.log` |
| `audit/normalizer.py` | outward interval enclosure of the infinite normalizer $Z_p(1)$ (75 digits, first 4,096 weights, analytic tails) | `audit/normalizer_run.log`, `audit/normalizer.json` |
| `audit/kernel_certificate.py` | the integer mixing bounds of the section on Boolean combinations | `audit/kernel_certificate_run.log` |
| `audit/extra.py` | the mixing kernel and its integer bound for small $m$, random parity decision trees, the replacement constants, and the near-dictator family of the remark on balance | `audit/extra_run.log` |
| `audit/final_constants.py` | the final constants $6.9103$, $4.9103$, $8.9083$, $9.0782$ | `audit/final_constants_run.log`, `audit/verification.json` |

Run from the repository root with Python 3.9 or later (the logs were produced with Python 3.9.6 on macOS with the versions pinned in `requirements.txt`):

```sh
python3 -m pip install -r requirements.txt
python3 run_checks.py
```

Exact arithmetic and the interval enclosures are proofs of the numerical statements they check. The floating-point antichain tests are consistency checks; they do not prove the weighted LYM inequality, which is cited.

## Lean

`lean/` holds 57 theorems in two modules (17 in `FEILemmas_Verified.lean`, 40 in `FEI_69103_Certified_And_Counterexamples.lean`) for Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. They cover the finite statements listed in the section on formal and computational checks: pivotal antichains, the Bessel polynomial identity, granularity-one supports, the central-binomial recurrence, the gate-normalizer algebra, the seven-bit Walsh table and both examples of the remark on balance. Two lemmas in the first module, `logConcave_conv_step` and `nmp_product_step_case_beta_ge_alpha`, concern the product step of normalized matching; the paper cites that theorem and no step of its proofs uses them. The analytic inequalities, the infinite normalizer and the theorem on Boolean combinations are proved in the paper, not in Lean. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. To build, audit the axioms and replay the kernel:

```sh
python3 lean/check_lean.py --lean /path/to/lean-4.33.1/bin/lean --mathlib-root /path/to/mathlib4
```

`lean/DEPENDENCIES.md` explains how to prepare the Mathlib checkout. The logs and `lean/verification.json` in the repository come from a run of `check_lean.py` on Lean 4.33.1 for macOS (arm64).

## Building the paper

```sh
cd paper
pdflatex main.tex
pdflatex main.tex
```
