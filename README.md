# A two-pole test of the Liu (2018) conjecture on the norm of the Bergman projection

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/KBDAI.XAWFW  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24573670](https://doi.org/10.5281/zenodo.24573670)  
**Preprint (Zenodo, v4):** [https://doi.org/10.5281/zenodo.25549378](https://doi.org/10.5281/zenodo.25549378)  
**Preprint (Zenodo, v3):** [https://doi.org/10.5281/zenodo.25533034](https://doi.org/10.5281/zenodo.25533034)  
**Preprint (Zenodo, v2.06):** [https://doi.org/10.5281/zenodo.25462457](https://doi.org/10.5281/zenodo.25462457)  
**Preprint (Zenodo, v2.04):** [https://doi.org/10.5281/zenodo.24573671](https://doi.org/10.5281/zenodo.24573671)  
**Lean 4 Formalization (tag `v2.05`, unchanged on `main`):** [https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v2.05/lean](https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v2.05/lean)  
**Palomar Registration (Theorems 1.1 and 3.5 on tag `v2.05`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000021&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000021&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/main/timestamps](https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/main/timestamps)

## Summary

Liu conjectured that the norm of the Bergman projection P on L^p of the upper half-plane equals Gamma(2/p) Gamma(2/p'), where 1/p + 1/p' = 1. Near p = 2, the conjecture implies the inequality K(F) = ||(I - P)(F log|F|)||^2 / ||F||^2 <= pi^2/12 for every zero-free F in the Bergman space A^2 satisfying the integrability and pointwise domination hypotheses of Proposition 3.1. For finite sums of simple poles S(z) = -sum_j a_j / (z - w_j) with a_j > 0 and Im w_j < 0, K(S^{1+eps}) tends to pi^2/12 as eps -> 0^+ with slope sigma(S) at eps = 0. We prove that sigma(S) < 0 for every S with two poles, so for each such S, K(S^{1+eps}) < pi^2/12 for all sufficiently small eps > 0 (depending on S). The two-pole results (Theorems 1.1 and 3.5) use the computer-checked 168-box interval-arithmetic bounds of Proposition 6.1. Liu's full norm conjecture remains open.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v2.05/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000021` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000021&version=1 registers 2 selected statements, for Theorems 1.1 and 3.5 only, on tag https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v2.05/lean ). 91 of 95 checked statements are proved unconditionally (including 33 of the 36 numbered results besides Proposition 6.1, and three intermediate steps stated from facts that are proved in the same Lean files), and 4 (Theorems 1.1 and 3.5, and two statements for Lemma 6.5) are proved from two inputs (for the theorems the interval-arithmetic bounds of Proposition 6.1 on its 168 boxes, computed by the archived program of this paper, and for Lemma 6.5 the cited interpolation bound of Ibrahimoglu (2016, equation (13))) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

## Contents

- `paper/Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4.pdf` — Preprint (v4, 37 pages).
- `paper/tex/` — Complete LaTeX source (`Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4.tex`, `sec6_computer.tex`, `appE_prefix.tex`, and `figures/`).
- `lean/` — Lean 4 formalization with explicit mathematical hypotheses where indicated (byte-identical to tag `v2.05`). See `lean/README.md` for verification instructions.
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (byte-identical to tag `v2.05`).
- `liu-2018-conjecture-two-pole-test/` — Section 6 interval-arithmetic certificate program, 168-box cover, archived box logs, and checksums (byte-identical to tag `v2.05`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization, comparator code, and certificate program (`lean/`, `comparator/`, `liu-2018-conjecture-two-pole-test/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2.06`** — [`timestamps/v2.06/TIMESTAMP_PROOF.md`](timestamps/v2.06/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2.06/SHA256SUMS.txt`](timestamps/v2.06/SHA256SUMS.txt) (638 files: PDF, source archive, lean/, comparator/, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 20:51:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980983** (`2026-12-20 21:32:39 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:48:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:25:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
