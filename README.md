# Unconditional Landau–Iwaniec $P_2$ Theorem for $C^2 + B$ over Every Characteristic-2 Finite Field $\mathbb{F}_{2^a}[T]$, Prime-Argument $P^2 + B$, and Higher Frobenius $C^p + B$

[![Verify Lean 4 & Python Certificates](https://github.com/l-tinuviel/landau-char2-fq/actions/workflows/verify.yml/badge.svg)](https://github.com/l-tinuviel/landau-char2-fq/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24860220.svg)](https://doi.org/10.5281/zenodo.24860220)

**Machine-checked Lean 4 core (27 universal theorems & exact arithmetic certificates, zero `sorry`, zero external dependencies) + LaTeX research draft + zero-dependency Python 3 verification suite.**

---

## Transparency & Verification Scope Disclosure

This repository is published openly as an **AI-assisted mathematical research draft** (not submitted to arXiv without human specialist verification):

- **Role & Process:** The research agenda, problem selection, multi-round iterative steering, and verification workflow were orchestrated by [`l-tinuviel`](https://github.com/l-tinuviel) (independent contributor, non-math background). The mathematical proofs, adversarial referee revisions (16-point audit resolved before release), LaTeX manuscript, Python verification suite, and Lean 4 formalization were produced with LLM agents.
- **What is 100% Machine-Verified (No Trust Needed):** All **27 algebraic, combinatorial, and exact integer-power theorems** in [`lean/`](lean/) compile cleanly in **Lean 4.36.0** (`lake build`, zero external dependencies, **zero `sorry`**, **zero custom axioms** — audited via `lake env lean AxiomCheck.lean` and GitHub Actions CI).
- **What is Numerically Certified in Python:** All outward-rounded exact integer quadrature certificates (unrestricted $P_2$ margin $\mathcal{C} \ge 0.01420181827594$, AP $P_2$ margin $643{,}480{,}454 / 10^{12} > 0$, mixed-Selberg $P_4$ margin $14{,}978{,}173{,}321{,}035{,}782 / 10^{16} > 0$, elementary Richert $P_3$ margin at $q = 2^{13}$) plus 67,994+ finite-field master-phase checks, 224 binary irreducible forced-factor checks, and 243 $\mathbb{F}_3[T]$ cube-root checks are verified in [`verify_paper_C.py`](verify_paper_C.py) (standard library only).
- **What Invites Human Peer Review:** The analytic number theory arguments in `main.tex` / `main.pdf` (Kloosterman dispersion estimates, Iwaniec well-factorable linear sieve prime-label transfer, mixed-dimension Selberg Laplace transform, and asymptotic transfers) have passed automated adversarial referee auditing but have **not yet been line-by-line verified by a human analytic number theorist**. Critiques, bug reports, and further Lean 4 formalizations are warmly welcomed!

---

## Lean 4 Machine-Checked Theorems (`lean/LandauChar2/`)

All core algebraic identities, sieve weight inequalities, and exact integer-power threshold certificates compile from scratch in ~2 seconds with `lake build`:

| Module | Paper Reference | Machine-Verified Theorems (Zero `sorry`) |
|---|---|---|
| [`Rings.lean`](lean/LandauChar2/Rings.lean) | Core foundation | Self-contained `CRing`, `CharTwo`, `CharThree`, divisibility & congruence, `char2_sq_add` ($(a+b)^2 = a^2 + b^2$), `char3_cube_add` / `char3_cube_sub` ($(a \pm b)^3 = a^3 \pm b^3$) |
| [`Char2MasterPhase.lean`](lean/LandauChar2/Char2MasterPhase.lean) | Prop 2.1, Lem 2.1 | `char2_u_plus_vr_sq_mod_Vell` ($(U+Vr_\ell)^2 \equiv m \pmod{V\ell}$), `char2_prime_div_equiv_ell` & `char2_prime_div_equiv_V` (exact coprimality equivalence), `char2_master_phase_congr` (unrestricted master congruence), `char2_ap_master_phase_congr` (AP master congruence), `char2_error_fraction_deg_unrestricted` / `char2_error_fraction_deg_ap` (error-fraction vanishing), `zero_remainder_pairing_identity` (Lem 2.1(c)) |
| [`PrimeArgAndCubic.lean`](lean/LandauChar2/PrimeArgAndCubic.lean) | Thm 1.4(a)–(b), Thm 1.5(b) | `binary_forced_W2_divisibility` & `binary_forced_W2_dvd` ($P^2 + B_* = W^2(U^2+T)$), `binary_forced_Tp1_factorization` ($P^2 + T = (T+1)(1+(T+1)U^2)$), and all four characteristic-3 cubic identities (`char3_cubic_deriv_cube`, `char3_cubic_denom_eq_neg_sq`, `char3_cubic_formula_one`, `char3_cubic_formula_two`) |
| [`SieveCertificates.lean`](lean/LandauChar2/SieveCertificates.lean) | Thms 1.1–1.5 | **`richert_weight_le_three_sub_omega`** & **`omega_le_two_of_richert_pos`** (universal Richert weight $W(G) > 0 \implies \Omega(G) \le 2$), `dispersion_unrestricted_budget` ($\alpha = 27/50$), `dispersion_ap_budget` ($\gamma < 14/2125$), `tau3_bilinear_area_145_over_96` ($\frac{3}{2} + \frac{1}{96} = \frac{145}{96} > \frac{3}{2}$), `frobenius_landau_27_gt_16` ($27 > 16$), and exact large-integer-power Sawin–Greaves certificates **`sawin_greaves_K12_passes`**, **`sawin_greaves_K11_fails`**, **`sawin_richert_K13_passes`** |

---

## Repository Contents

- `lean/` — Standalone pure Lean 4.36.0 verification library (`lakefile.toml`, `lean-toolchain`, `LandauChar2.lean`, `LandauChar2/*.lean`, `AxiomCheck.lean`).
- `main.tex` — Complete `amsart` LaTeX manuscript (single-file, embedded bibliography).
- `main.pdf` — Compiled PDF generated via `pdflatex`.
- `verify_paper_C.py` — Standalone Python 3 verification suite (standard library only) confirming all 6 finite & quadrature checks cited in Section 6.
- `.zenodo.json` — Metadata for automated Zenodo DOI archival on release.
- `.github/workflows/verify.yml` — Continuous integration verifying Lean 4 build, zero-`sorry` / axiom audit, and Python suite on every push.

---

## Quick Verification Commands

```bash
# 1. Machine-verify all 27 Lean 4 theorems & audit axioms (requires Lean 4 / elan)
cd lean
lake build
lake env lean AxiomCheck.lean

# 2. Run all 6 Python verification suites (zero external packages)
cd ..
python3 verify_paper_C.py

# 3. Rebuild PDF from LaTeX source
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## License

- Lean 4 code and Python verification script: **MIT License** (reusable freely with attribution).
- Research manuscript (`main.tex`, `main.pdf`): **CC BY 4.0** (attribution required).
