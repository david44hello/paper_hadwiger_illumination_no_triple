# Hadwiger's (1957) Illumination Conjecture Holds for Polytopes Where No Direction Illuminates Three Vertices

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/HSTXB.FHPCG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25725662  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25705721

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in ℝᵈ can be illuminated by at most 2ᵈ directions, and that 2ᵈ directions are necessary only for parallelotopes. We prove this for every polytope in which no direction illuminates three vertices. More generally, let X be a set of boundary points of a convex body K such that no direction illuminates three points of X. We prove that the minimum number of directions illuminating X is at most the volume of K + X divided by the volume of K. This ratio is at most 2ᵈ, and 2ᵈ directions are necessary precisely when K is a parallelotope and X contains every vertex of K. The minimum number of directions is also at most the least mass of a measure that majorizes all translates, by points of X, of any one probability measure on the interior of K. If X consists of extreme points and some direction illuminates two of them, then this mass exceeds the minimum number of directions by a positive constant that does not depend on the probability measure. For products we characterize the finite sets S of boundary points such that, for every set X as above, each subset of X × S contains a subset with the same illumination number in which no direction illuminates three points. In dimension d ≥ 3 we also prove that every convex body that contains 2ᵈ − 1 pairwise antipodal points and is not a parallelotope has illumination number exactly 2ᵈ − 1, with no restriction on its other extreme points. Together with the volume bound this shows that 2ᵈ − 1 directions illuminate any 2ᵈ + 2 boundary points of a convex body in dimension d ≥ 3 that is not a parallelotope.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_no_triple/tree/main/lean

**Complete formalization.** All 13 numbered theorems, corollaries, and propositions of version 2 of the paper (13 compared declarations, all 13 proved directly with zero conditional statements) are proved unconditionally in Lean 4 (`v4.37.1`) from Mathlib using only Lean's three standard axioms, with no external results assumed, no custom axioms, and no assumed computer checks. Lean 4 and nanoda checked the proofs, and `lake comparator` matched all 13 proved statements against `lean/RegistryChallenge.lean`. See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/CLAIM_MAP.tsv` for the full list of declarations and verification details.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_no_triple/

## Contents

- `paper/hadwiger_illumination_no_triple_v2.pdf`: the paper (v2, 26 pages).
- `paper/hadwiger_illumination_no_triple_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_no_triple/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_no_triple/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 08:17:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981967** (`2026-12-28 08:29:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_no_triple/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_no_triple/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 18:35:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982046** (`2026-12-28 18:41:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
