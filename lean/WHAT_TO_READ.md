# What to Read

This Lean 4 (`v4.37.1`) project formalizes 20 declarations covering **Lemma 4.1** (`L > 0`), **Remark 3.1** (holomorphic family), and **Theorems 1–5** from version 1 of *No Magnetic Field, However Strong, Can Lift the Energy Ceiling That Radiation Drag Sets for a Confined Charge* (`10.5281/zenodo.25747070`), up to the scope limits noted below. Every proof is derived using only Lean's three standard axioms, with no custom axioms, no assumed external results, and no `sorry` outside `RegistryChallenge.lean`.

The comments above the compared theorems summarize their main statements, and all other comments of the library (including file headers) are short descriptions that do not always repeat every hypothesis. What is proved is the exact Lean signature below each comment.

## Recommended Reading Order

1. **[`README.md`](README.md)** — Verification summary, exact theorem-by-theorem scope limits, what lies outside Lean, and build/check commands.
2. **[`CLAIM_MAP.tsv`](CLAIM_MAP.tsv)** — One-to-one mapping from Lemma 4.1, Theorems 1–5, and Remark 3.1 (version 1 numbering) to the 20 compared declarations in `RadiationReaction`.
3. **[`RegistryChallenge.lean`](RegistryChallenge.lean)** — Self-contained challenge file containing all shared definitions and all 20 compared theorem statements with open proof bodies.
4. **[`RadiationReaction/Defs.lean`](RadiationReaction/Defs.lean)** — Exact mirror of all shared definitions in `RegistryChallenge.lean`: physical parameters (`PhysParams`), 3D Euclidean kinematics and electromagnetic diagnostics, modified Bessel function `besselK` (DLMF 10.32.9 integral), Ritus–Erber Gaunt factor `gaunt` and `gauntAlt`, Maxwell's equations (`SatisfiesMaxwellAt`), the three mass-shell-consistent models (`IsModel1Solution`, `IsModel2Solution`, `IsModel3Solution`), and scaling functions (`PhiHat`, `Phi`, `hillasCeiling`, `PhiHat_QED`, `PhiHat_kappa`).
5. **[`RadiationReaction/Paper/Statements.lean`](RadiationReaction/Paper/Statements.lean)** — The 20 compared public theorem statements, proved directly from the proof modules below.
6. **[`RadiationReaction/Witnesses.lean`](RadiationReaction/Witnesses.lean)** — Compiled consistency witnesses and definitional equivalences: `cross3_eq_matrix_crossProduct`, `wEffSq_nonneg`, `PhiHat_eq_gamma_pow_four_mul_beta_pow_five`, `Phi_eq_gamma_pow_four_mul_beta_pow_three`, `witness_rectilinear_moving` (a moving trajectory simultaneously satisfying Models 1, 2, and 3), and `witness_vacuum_plane_wave` (a non-trivial vacuum Maxwell wave with `A_- = 0` and `A_+ ≠ 0`).
7. **Core proof modules** (in [`RadiationReaction/Proofs/`](RadiationReaction/Proofs/)):
   - `LemmaBallCurv.lean` — Self-contained proof of Lemma 4.1 (base and shifted `L^1`/`L^2` ball total-curvature inequalities for `C^2` unit-speed curves of length `L > 0` in the closed ball of radius `R`).
   - `Kinematics.lean` — Relativistic kinematics, arc-length reparameterization, curvature identities shared across Models 1–3, and the `PhiHat` bijection and `C^2` regularity (`theorem_1_phiHat_bijection_proof`).
   - `Theorem1a.lean` — Model 1 radiative Hillas–Curvature ceiling, boundary circular and straight-diameter asymptotic sharpness, an unconstrained-`γ(0)` `C^∞` ramp-plus-chord trajectory strictly inside the open ball `B_R`, and the minimax bound `sup_{η > 0} U(η) / √(1 + η²) = H(u_*) ≤ H(2/3) < 1.668`.
   - `Theorem1b.lean` — Model 2 Schott energy bounds, non-asymptotic full Landau–Lifshitz ceiling in static uniform fields, and explicit two-sided comparison `B_Phi ≤ B_1b ≤ C_+ B_Phi` for `d < 1`.
   - `Theorem2.lean` — Signed-charge pointwise `γ`-cancellation identity, 3D ideal-MHD instantaneous and weighted-integral synchrotron burnoff ceilings, existential threshold `γ_eq > Γ_fl` for subluminal attainment in uniform crossed fields, full-LL `β`-free corollaries, Lorentz-invariant floor `w_eff ≥ E_*/γ`, and the three burnoff-escape alternatives.
   - `Theorem3.lean` — Exact full-LL pure-magnetic `coth` cooling envelope, fixed-action injection sensitivity, full Picard–Lindelöf ODE existence proof in normalized units (`m = c = |q| = τ_0 = 1`) for the smooth planar magnetic-barrier order-reversal counterexample, Model 1 closed-form `B`-independent geometric cooling, and driven supercritical dwell-length ceiling.
   - `Theorem4a.lean` — Exact finite-`γ` 6D Maxwell divergence identity for `C^1` fields, strict vacuum contraction bound, causal source-sign criterion, and integrated vacuum magnetic 6D Jacobian compression for a given `C^2` local flow `Φ` of `V_LL`.
   - `Theorem4b.lean` — Exact full-LL 3D forward-wave derivative cancellation, along-trajectory `p_-`-tilde identity (`A_- = 0`), `E_z = 0` integral law generalizing Di Piazza's 1D solution, and Remark 3.1's holomorphic vacuum Maxwell wave family.
   - `BesselK.lean` & `Theorem5a.lean` — Analytic modified-Bessel `K_ν` properties from the integral representation, equivalence of the two Ritus–Erber Gaunt integrals, `g(0) = 1`, `g'(χ) < 0`, strict monotonicity of `ψ(χ) = χ^{4/3} g(χ)`, and exact limit `ψ(χ) → c_Q`.
   - `Theorem5b.lean` — Uniqueness and classical / non-relativistic / strong-field QED scaling asymptotes of the circular-orbit rate equation `eqRate = E_0 / E_S` (without linking to `IsModel3Solution`), fixed-energy sharp-corner quantum suppression (`δ^{1/3}`), non-perturbative 3D Model 3 ceiling under bounded magnetic field (with high-`χ` asymptote and pointwise `a_B → 0+` convergence of `invOnIci (PhiHat_QED a_B)` to `invOnIci PhiHat`), and non-perturbative 3D Model 3 ceiling under bounded geometric curvature.
8. **[`PrintAxioms.lean`](PrintAxioms.lean)** and **[`scripts/check.sh`](scripts/check.sh)** — Axiom printout and verification commands (`scripts/audit.py`, `lake build`, `PrintAxioms.lean`, and `lake --no-cache comparator`).

## Verification Checks

- **Lean 4 (`v4.37.1`)** builds the full library and type-checks every proof step with no `sorry` outside `RegistryChallenge.lean`.
- **nanoda** independently replays and verifies the exported proof terms from scratch.
- **Comparator** checks that the 20 proved theorems in `RegistrySolution` have identical names, definitions, and types to the 20 statements in `RegistryChallenge.lean` and use only Lean's three standard axioms. Comparator checks Lean declarations against each other; it does not check the English prose of the paper.

## Scope Limits and What Lies Outside Lean

- **Theorem 1(a)(3):** Conjunct (3) of `theorem_1a_sharpness_and_tightness` does not constrain the initial energy `lorentzGamma P (p 0)` and does not bound the Eq. `(3.1)` ratio directly; thus fixed-`γ_0` global tightness of Eq. `(3.1)` is not proved in Lean.
- **Theorem 1(b)(4):** Lean proves the explicit two-sided ratio bound `B_Phi ≤ B_1b ≤ C_+ B_Phi` for `d < 1` with closed-form `C_+` (which equals `1` at `ε_E = ε_B = d = 0`) rather than a separate limit clause.
- **Theorem 2(2)(c):** Lean proves existence of a threshold `γ_eq > Γ_fl` above which a subluminal momentum state attains equality, without proving minimality of `γ_eq` or stating the explicit velocity components `(β_x, β_y, β_z)`.
- **Theorem 4(a)(ii):** Lean takes a local `C^2` 6D flow `Φ` of `V_LL` as a hypothesis; Weyl's lemma and general ODE smooth dependence on initial data are not formalized.
- **Theorem 5(b)(i):** Lean proves uniqueness and the three scaling asymptotes for the standalone circular-orbit rate equation `eqRate = E_0 / E_S`; derivation from a circular `IsModel3Solution` trajectory is not formalized.
- **Theorem 5(b)(iii)(4):** Lean proves pointwise `a_B → 0+` convergence `invOnIci (PhiHat_QED a_B) y → invOnIci PhiHat y`; full `hillasCeiling` convergence as `a_B → 0+` is not stated separately.
- **Other paper content outside Lean:** The trivial `L = 0` remark in Lemma 4.1, Remark 3.1's informal remark on symmetry axes of axisymmetric `TM_01`/`TE_01` beams, Section 5's 57,808 numerically integrated orbits, Figures 1–4, Tables 1–6, decimal numerical evaluations (`157.56 MeV`, `289.3 GeV`, `c_Q ≈ 0.5563810015`, `M_* ≈ 1.667644`), Appendix Remarks A.1–A.2, and the four open questions in Section 6.
