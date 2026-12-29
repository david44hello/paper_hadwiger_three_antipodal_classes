# Polytopes Whose Vertices Split into Three Antipodal Sets Satisfy Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/JJKJG.TWZJV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25725073  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25725072

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in $\mathbb{R}^d$ can be illuminated by at most $2^d$ directions, and that $2^d$ directions are necessary only for parallelotopes. We prove this for every polytope whose vertices split into three antipodal sets, that is, into three classes such that no direction illuminates two vertices of the same class. One direction may illuminate three vertices of different classes. More generally, let $X$ be a finite set of boundary points of a convex body $K$ that has such a division into three classes. We prove that the least number of directions illuminating $X$ is at most the volume of $K+X$ divided by the volume of $K$. This ratio is at most $2^d$, and $2^d$ directions are necessary precisely when $K$ is a parallelotope and $X$ contains all its vertices. For such $X$ the least number of directions is also at most the mass of the least measure that dominates all translates by the points of $X$ of any one probability measure on the interior of $K$. A condition on supporting planes allows a fourth class. Without any division into classes, we prove the volume bound when each supporting linear function needed to test illumination takes at most two values on $X$, and under two weaker conditions on the order of these values, with the equality cases. Finally, the volume ratio is at least three for every set of vertices of a polytope that cannot be illuminated by two directions, if the linear function of each facet takes at most four values on the vertices. The proofs count translates of the points that a list of directions, one for each point of a chosen subset of $X$, leaves unilluminated.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_three_antipodal_classes/tree/main/lean

**Complete formalization.** All nine numbered theorems and both corollaries of version 1 of the paper (15 compared declarations: 14 for the numbered results plus the abstract's volume chain, all 15 proved directly with zero conditional statements) are proved unconditionally in Lean 4 (`v4.37.1`) from Mathlib using only Lean's three standard axioms, with no external results assumed, no custom axioms, and no assumed computer checks. Lean 4 and nanoda checked the proofs, and `lake comparator` matched all 15 proved statements against `lean/RegistryChallenge.lean`. See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/CLAIM_MAP.tsv` for the full list of declarations and verification details.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_three_antipodal_classes/

## Contents

- `paper/hadwiger_three_antipodal_classes_v1.pdf`: the paper (v1, 16 pages).
- `paper/hadwiger_three_antipodal_classes_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 18:20:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982046** (`2026-12-28 18:41:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
