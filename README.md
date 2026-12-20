# A two-pole test of the Liu (2018) conjecture on the norm of the Bergman projection

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version:** v2.06 (December 20, 2026; Lean wording standardized, mathematics, 168-box certificate, and cited `v2.05` Lean proof unchanged)  
**First Version:** November 11, 2026 (first public Zenodo release: v2.04, November 27, 2026, 01:03 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24573670](https://doi.org/10.5281/zenodo.24573670)  
**Preprint (Zenodo, v2.06):** [https://doi.org/10.5281/zenodo.25462457](https://doi.org/10.5281/zenodo.25462457)  
**Preprint (Zenodo, v2.04):** [https://doi.org/10.5281/zenodo.24573671](https://doi.org/10.5281/zenodo.24573671)  
**Lean 4 Formalization (tag `v2.05`, unchanged on `main`):** [https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v2.05/lean](https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v2.05/lean)  
**Palomar Registration (Theorems 1.1 and 3.5 on tag `v2.05`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000021&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000021&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/main/timestamps](https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/main/timestamps)

## Summary

Liu conjectured that the norm of the Bergman projection P on L^p of the upper half-plane equals Gamma(2/p) Gamma(2/p'), where 1/p + 1/p' = 1. Near p = 2, the conjecture implies the inequality K(F) = ||(I - P)(F log|F|)||^2 / ||F||^2 <= pi^2/12 for every zero-free F in the Bergman space A^2 satisfying the integrability and pointwise domination hypotheses of Proposition 3.1. For finite sums of simple poles S(z) = -sum_j a_j / (z - w_j) with a_j > 0 and Im w_j < 0, K(S^{1+eps}) tends to pi^2/12 as eps -> 0^+ with slope sigma(S) at eps = 0. We prove that sigma(S) < 0 for every S with two poles, so for each such S, K(S^{1+eps}) < pi^2/12 for all sufficiently small eps > 0 (depending on S). The two-pole results (Theorems 1.1 and 3.5) use the computer-checked 168-box interval-arithmetic bounds of Proposition 6.1. Liu's full norm conjecture remains open.

## Lean 4 Formalization

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-11-29-000021 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000021&version=1) for the two main theorems.

- **Lean source (tag `v2.05`, unchanged on `main`):** [tree/v2.05/lean](https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v2.05/lean)
- **Scope details:** 33 of 36 numbered mathematical results are proved outright in Lean 4 using only Lean's three standard axioms (zero custom axioms). Theorems 1.1 and 3.5 take Proposition 6.1's computer-checked 168-box interval-arithmetic bounds (archived in `liu-2018-conjecture-two-pole-test/`, verified by computer outside Lean; all 168 transcribed entries checked against the archived logs) as one explicit hypothesis. Lemma 6.5 separately takes the cited scalar interpolation bound H4 (Ibrahimoglu 2016, *J. Inequal. Appl.* 2016:93, Sec. 3.2 eq. (13)). The two-pole cutoff can depend on the pair and Liu's full norm conjecture remains open. On tag `v2.05`, the Palomar registration covers Theorems 1.1 and 3.5 given the 168-box hypothesis, while the standalone `lake comparator` check using `nanoda 0.4.32` covers all 95 selected statements in the comparator roster.

## Contents

- `paper/Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v2.06.pdf` — Preprint (v2.06, 38 pages; mathematics unchanged from v2.04).
- `paper/tex/` — Complete LaTeX source (`Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v2.06.tex`, `sec6_computer.tex`, `appE_prefix.tex`, and `figures/`).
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
