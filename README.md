# No Magnetic Field, However Strong, Can Lift the Energy Ceiling That Radiation Drag Sets for a Confined Charge

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/RVHCR.VLWKS  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25747070  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25747069

## Abstract

An accelerated charge radiates, and the radiation slows it down. How much energy can a charged particle reach in a bounded region, and what does the radiation do to its motion? We prove five laws for three-dimensional motion in prescribed electromagnetic fields. They concern three models: the Lorentz force with the dominant radiation drag, the full Landau–Lifshitz equation, and the drag reduced by the mean quantum factor of Ritus and Erber. (1) With the dominant drag, a particle in a ball in which the electric field is bounded has an explicit energy ceiling that no magnetic field can lift, however strong it is. In the classical limit, some orbits come within a factor of 1.668 of this ceiling. (2) With the same drag, an ultrarelativistic electron that is not losing energy in an ideal magnetohydrodynamic flow of speed at most $`\beta c`$ has a critical synchrotron photon energy of at most $`158\,\Gamma\beta`$ MeV, where $`\Gamma=(1-\beta^2)^{-1/2}`$. (3) In every static magnetic field, the full Landau–Lifshitz equation cools a particle by an exact hyperbolic-cotangent law, which bounds its energy by the field met along the orbit, whatever the initial energy. (4) The full Landau–Lifshitz flow strictly contracts six-dimensional phase-space volume wherever a vacuum field does not vanish. Di Piazza's solution for plane waves extends to an exact identity along the orbits in three-dimensional forward waves. (5) The quantum factor $`g(\chi)`$ strictly decreases, while $`\chi^{4/3}g(\chi)`$ strictly increases to an explicit constant. Hence the equilibrium energy on a circle of fixed radius grows with the electric field $`E_0`$ as $`E_0^{3/4}`$ in strong fields, and not as $`E_0^{1/4}`$, and the ceiling (1) has quantum versions if the magnetic field or the curvature of the orbit is bounded. In 57,808 numerically integrated orbits, no law that applies is violated, and data from colliders, flares of the Crab Nebula, laser experiments and cosmic accelerators show the scales.

## Lean 4 Source

Lean 4 source: https://github.com/david44hello/paper_radiation_reaction_five_laws/tree/main/lean (checked with lake comparator and nanoda).

Theorem numbers as in version 1 of the paper.

Lean 4 formalization (`RadiationReaction`, `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`) of 20 compared declarations covering **Lemma 4.1** (`L > 0`), **Remark 3.1** (holomorphic family), and **Theorems 1–5** from version 1 of *No Magnetic Field, However Strong, Can Lift the Energy Ceiling That Radiation Drag Sets for a Confined Charge* (`10.5281/zenodo.25747070`, concept DOI `10.5281/zenodo.25747069`). All 20 formalized statements are proved using only Lean's three standard axioms, with no external results assumed. Comparator verifies that the 20 proved theorems match their stated Lean declarations in `lean/RegistryChallenge.lean`. Scope exceptions (see [`lean/README.md`](lean/README.md)): unconstrained `γ(0)` and no Eq. `(3.1)` ratio bound in Theorem 1(a)(3), existential non-minimal `γ_eq` without explicit `(β_x, β_y, β_z)` in Theorem 2(2)(c), a given `C^2` local flow `Φ` in Theorem 4(a)(ii), standalone circular-orbit rate equation without `IsModel3Solution` derivation in Theorem 5(b)(i), pointwise inverse limit rather than full `hillasCeiling` limit in Theorem 5(b)(iii)(4), plus Section 5's 57,808 numerically integrated orbits, Figures 1–4, Tables 1–6, decimal numerical evaluations, Remark 3.1's axisymmetric beam-axis remark, Appendix Remarks A.1–A.2, and the four open questions in Section 6.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_radiation_reaction_five_laws/

## Contents

- `paper/radiation_reaction_five_laws_v1.pdf`: the paper (v1, 30 pages).
- `paper/radiation_reaction_five_laws_v1.tex`: its LaTeX source.
- `paper/fig1_hillas_curvature_law.pdf, paper/fig2_burnoff_crab_flares.pdf, paper/fig3_cooling_and_lightcone.pdf, paper/fig4_qed_gaunt_scaling.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: repository license and copyright notice.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:20:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_radiation_reaction_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (29 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 15:03:04 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 15:03 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
