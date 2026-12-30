# No Magnetic Field Can Lift the Energy Ceiling That Classical Radiation Drag Sets for a Confined Charge

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/RVHCR.VLWKS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25811871  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25747069  
**Hexagon Math:** https://hexagonmath.org/2612.11770

## Abstract

An accelerated charge radiates, and the radiation slows it down. How much energy can a charged particle then reach in a bounded region? Without radiation, the limit grows with the magnetic field. We prove that under the Lorentz force with the dominant classical radiation drag, every orbit in a ball with bounded electric field has an explicit energy ceiling, set by the size of the ball, the electric field, and the initial energy. No magnetic field can lift it, however strong it is. The reason is geometric: a long orbit in the ball must bend, and bending costs energy. In the limit of weak electric fields, some orbits come within a factor of 1.668 of the ceiling. The full Landau–Lifshitz equation has a ceiling under explicit bounds on the fields and on their rate of change, and a quantum model has one if the magnetic field or the curvature of the orbit is bounded. We also prove laws for the emitted photons, for cooling, and for phase space.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_radiation_reaction_five_laws/tree/main/lean (checked with lake comparator and nanoda 0.4.32). Formalization (`RadiationReaction`, `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`) of 20 compared declarations covering Lemma 4.1 (`L > 0`), Remark 3.1 (holomorphic family), and Theorems 1-5. Version 2 has the same five theorems, with the same numbers of theorems, parts, and equations: Section 3 gives them in short form, and the complete statements formalized in Lean open Appendices A to E. All 20 formalized statements are proved unconditionally using only Lean's three standard axioms, with no custom axioms and no external results assumed; Comparator verifies that the 20 proved theorems match their stated Lean declarations in `lean/RegistryChallenge.lean`. Not formalized (see `lean/README.md` for full details): Propositions A.3 and A.4 and Remarks A.5-A.7 and E.1 (added in version 2), unconstrained `gamma(0)` and the Eq. (3.1) ratio bound in Theorem 1(a)(3), the separate `B_1b / B_Phi -> 1` limit clause in Theorem 1(b)(4), existential non-minimal `gamma_eq` without explicit `(beta_x, beta_y, beta_z)` in Theorem 2(2)(c), a given `C^2` local flow `Phi` in Theorem 4(a)(ii), standalone circular-orbit rate equation without `IsModel3Solution` derivation in Theorem 5(b)(i), pointwise inverse limit rather than full `hillasCeiling` limit in Theorem 5(b)(iii)(4), the trivial `L = 0` remark in Lemma 4.1, Remark 3.1's axisymmetric beam-axis remark, Remarks A.1-A.2, Section 5 and Appendices F-G (numerical orbit simulations and published-data comparisons), Figures 1-8, Tables 1-6, decimal numerical evaluations, and Open Questions 6.1-6.4 in Section 6.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_radiation_reaction_five_laws/

## Contents

- `paper/radiation_reaction_five_laws_v2.pdf`: the paper (v2, 43 pages).
- `paper/radiation_reaction_five_laws_v2.tex`: its LaTeX source.
- `paper/figures/fig_ceiling.pdf, paper/figures/fig_orbit.pdf, paper/figures/fig_law1.pdf, paper/figures/fig_law2.pdf, paper/figures/fig_law34.pdf, paper/figures/fig_law5.pdf, paper/figures/fig_errors.pdf, paper/figures/fig_rings.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:20:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:55:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982373** (`2026-12-30 23:09:42 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (29 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 15:03:04 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 15:03 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
