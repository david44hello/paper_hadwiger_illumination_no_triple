# Hadwiger's (1957) Illumination Conjecture Holds for Polytopes Where No Direction Illuminates Three Vertices

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/HSTXB.FHPCG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25705722  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25705721

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in ℝᵈ can be illuminated by at most 2ᵈ directions, and that 2ᵈ directions are necessary only for parallelotopes. We prove this for every polytope in which no direction illuminates three vertices. More generally, let X be a set of boundary points of a convex body K such that no direction illuminates three points of X. We prove that the minimum number of directions illuminating X is at most the volume of K + X divided by the volume of K. This ratio is at most 2ᵈ, and 2ᵈ directions are necessary precisely when K is a parallelotope and X contains every vertex of K. The proof counts all unilluminated points after a random choice of directions and uses matching theory to combine the resulting bounds on odd sets. In dimension d ≥ 3 we also prove that every convex body that contains 2ᵈ − 1 pairwise antipodal points and is not a parallelotope has illumination number exactly 2ᵈ − 1, with no restriction on its other extreme points. Together the two results show that 2ᵈ − 1 directions illuminate any 2ᵈ + 2 boundary points of a convex body in dimension d ≥ 3 that is not a parallelotope.

## Contents

- `paper/hadwiger_illumination_no_triple_v1.pdf`: the paper (v1, 13 pages).
- `paper/hadwiger_illumination_no_triple_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 08:17:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981967** (`2026-12-28 08:29:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
