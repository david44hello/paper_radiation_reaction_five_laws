<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the 20 proved theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_radiation_reaction_five_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Five Exact 3D Laws for Relativistic Radiation Reaction

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026–now. All rights reserved.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_radiation_reaction_five_laws).

Formalization of **Lemma 4.1** (`L > 0`), **Remark 3.1** (holomorphic family), and **Theorems 1–5** (20 compared declarations in `RadiationReaction`, `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`) of version 1 of *No Magnetic Field, However Strong, Can Lift the Energy Ceiling That Radiation Drag Sets for a Confined Charge* (`10.5281/zenodo.25747070`, concept DOI `10.5281/zenodo.25747069`), subject to the scope limits listed below. Lean proves all 20 statements using only its three standard axioms, with no custom axioms and no external results assumed. Comparator verifies that the 20 proved theorems match their stated Lean declarations in `RegistryChallenge.lean`.

## Scope: What Is Formalized vs. Scope Limits

- **Lemma 4.1 (`lemma_4_1_ball_curvature`, Eqs. `(4.1)`–`(4.2)`):** Self-contained proof of the base and shifted `L^1` and `L^2` ball total-curvature inequalities for `C^2` unit-speed curves of positive length `L > 0` inside the closed ball of radius `R > 0` (the trivial `L = 0` remark `0 ≥ 0` is omitted).
- **Theorem 1 (`theorem_1_phiHat_bijection`, `theorem_1a_hillas_model1`, `theorem_1a_sharpness_and_tightness`, `theorem_1b_hillas_model2`, Eqs. `(3.1)`–`(3.2)`):** Strict monotonicity and `C^2` bijection of `PhiHat`; the magnetic-field-independent Model 1 radiative Hillas–Curvature ceiling; boundary circular steady-state and straight-diameter asymptotic sharpness; an unconstrained-`γ(0)` `C^∞` Model 1 ramp-plus-chord trajectory strictly inside the open ball `B_R` (with prescribed fields, matching Model 1) attaining `(√(1 + η²) − ε) γ_curv` (without constraining `γ(0)` or bounding the Eq. `(3.1)` ratio, so fixed-`γ_0` global tightness of Eq. `(3.1)` is not proved in Lean); the minimax bound `sup_{η > 0} U(η) / √(1 + η²) = H(u_*) ≤ H(2/3) < 1.668`; and the Model 2 static-uniform-field Schott bounds, non-asymptotic full-LL ceiling, and explicit two-sided comparison `B_Phi ≤ B_1b ≤ C_+ B_Phi` for `d < 1` (with closed-form factor `C_+` equal to `1` at `ε_E = ε_B = d = 0`, rather than a separate limit clause).
- **Theorem 2 (`theorem_2_part1_gamma_cancellation`, `theorem_2_part2_ideal_mhd`, `theorem_2_part3_full_ll`, `theorem_2_part4_escape_alternatives`, Eqs. `(3.3)`–`(3.5)`):** Exact signed-charge pointwise `γ`-cancellation identity; instantaneous and `w_eff`-weighted integral 3D ideal-MHD synchrotron burnoff ceilings; existence of a threshold `γ_eq > Γ_fl` above which a subluminal momentum state attains equality in uniform crossed fields (without proving minimality of `γ_eq` or stating the explicit velocity components `(β_x, β_y, β_z)`); full covariant Landau–Lifshitz `β`-free ideal-MHD corollaries (`dE/dt = 0` and static uniform fields); Lorentz-invariant floor `w_eff ≥ E_*/γ`; and the three Model 1 burnoff-escape alternatives.
- **Theorem 3 (`theorem_3a_pure_magnetic_cooling`, `theorem_3b_geometric_cooling`, `theorem_3c_driven_dwell_ceiling`, Eqs. `(3.6)`–`(3.8)`):** Exact full-LL pure-magnetic `coth` cooling law and initial-energy-free upper envelope in arbitrary `C^1` static 3D magnetic fields, fixed-action injection sensitivity, and full Picard–Lindelöf ODE existence in normalized units (`m = c = |q| = τ_0 = 1`) of the smooth planar magnetic-barrier order-reversal counterexample (`γ_L(0) = 2 < 3 = γ_H(0)` with `γ_H(100) < γ_L(100) = 2`); Model 1 closed-form `B`-independent geometric cooling; and the driven supercritical dwell-length ceiling.
- **Theorem 4 & Remark 3.1 (`theorem_4a_phase_space_contraction`, `theorem_4b_lightcone_law`, `remark_3_1_holomorphic_vacuum_maxwell`, Eqs. `(3.9)`–`(3.13)`):** Exact finite-`γ` 6D Maxwell divergence identity for `C^1` fields, strict vacuum contraction bound (`< 0` wherever `(E, B) ≠ (0, 0)`), causal source-sign criterion, and integrated vacuum magnetic 6D Jacobian compression for a given `C^2` local 6D flow `Φ` of `V_LL` (taking flow existence and `C^2` smoothness as a hypothesis, without formalizing Weyl's lemma or ODE smooth dependence on initial data); exact full-LL 3D forward-wave derivative cancellation, along-trajectory `p_-`-tilde identity, and `E_z = 0` integral law; and the holomorphic transverse multipole family of non-planar 3D vacuum Maxwell fields with `A_- = 0` (the informal remark on symmetry axes of axisymmetric `TM_01`/`TE_01` modes is not formalized).
- **Theorem 5 (`theorem_5a_gaunt_monotonicity`, `theorem_5b_i_circular_scaling`, `theorem_5b_ii_sharp_corner`, `theorem_5b_iii_qed_bounded_B`, `theorem_5b_iv_qed_bounded_curvature`, Eqs. `(3.14)`–`(3.16)`):** Analytic properties of the Ritus–Erber quantum synchrotron Gaunt factor from the integral definition of `K_ν` (equivalence of both integral forms, `g(0) = 1`, `g'(χ) < 0`, strict increase of `χ^{4/3} g(χ)` to `c_Q = 16 Γ(2/3) / (27 · 3^{1/3})`); unique root and classical, non-relativistic, and strong-field QED scaling asymptotes of the circular-orbit QED rate equation `eqRate = E_0 / E_S` (derivation from a circular `IsModel3Solution` orbit is not formalized); fixed-energy sharp-corner quantum suppression (`δ^{1/3}` scaling); non-perturbative 3D Model 3 ceiling under bounded `‖B‖ ≤ B_0` with high-`χ` asymptote and pointwise `a_B → 0+` convergence of `invOnIci (PhiHat_QED a_B) y` to `invOnIci PhiHat y` (full `hillasCeiling` convergence is not stated separately); and non-perturbative 3D Model 3 ceiling under bounded geometric curvature `κ ≤ κ_max` (with no bound on `B`).
- **Consistency witnesses:** `RadiationReaction/Witnesses.lean` proves `cross3_eq_matrix_crossProduct`, `wEffSq_nonneg`, `witness_rectilinear_moving` (a moving orbit simultaneously satisfying Models 1, 2, and 3), and `witness_vacuum_plane_wave` (a non-trivial vacuum Maxwell wave with `A_- = 0` and `A_+ ≠ 0`).
- **What lies outside Lean:** Fixed-`γ_0` global tightness of Eq. `(3.1)` in Theorem 1(a)(3), minimal `γ_eq` and explicit `(β_x, β_y, β_z)` in Theorem 2(2)(c), flow existence / Weyl's lemma in Theorem 4(a)(ii), derivation of the circular-orbit rate equation `eqRate = E_0 / E_S` from a circular `IsModel3Solution` orbit in Theorem 5(b)(i), full `hillasCeiling` `a_B → 0+` convergence in Theorem 5(b)(iii)(4), the separate `B_1b / B_Phi → 1` limit clause in Theorem 1(b)(4), the trivial `L = 0` remark in Lemma 4.1, Remark 3.1's axisymmetric beam-axis remark, Section 5's 57,808 numerically integrated orbits, Figures 1–4, Tables 1–6, decimal numerical evaluations (`157.56 MeV`, `289.3 GeV`, `c_Q ≈ 0.5563810015`, `M_* ≈ 1.667644`), Appendix Remarks A.1–A.2, and the four open questions in Section 6.

## Reading Guide and Claim Map

- [`WHAT_TO_READ.md`](WHAT_TO_READ.md) — Reading guide for the Lean source modules and exact scope boundaries.
- [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) — Mapping of all 20 compared statements to declarations in `RadiationReaction` and `RegistryChallenge.lean`.
- [`RegistryChallenge.lean`](RegistryChallenge.lean) — Self-contained challenge file containing all shared definitions and all 20 compared theorem statements.
- [`comparator.json`](comparator.json) — Comparator configuration listing the 20 compared theorems and permitted standard axioms.

## How to Verify

Install Lean 4 via `elan` (which reads `lean-toolchain`: `leanprover/lean4:v4.37.1`), then run from `lean/`:

```bash
bash scripts/check.sh
```

This runs static hygiene checks (`scripts/audit.py`), builds `RadiationReaction`, `RegistryChallenge`, and `RegistrySolution`, prints the axioms of all 20 compared theorems and witnesses via `PrintAxioms.lean`, and runs `lake --no-cache comparator`. Expected final line: `ALL CHECKS PASSED.`
