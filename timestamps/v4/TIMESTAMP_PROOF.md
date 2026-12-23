# Cryptographic Timestamp Proof — paper_liu-2018-conjecture-two-pole-test (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_liu-2018-conjecture-two-pole-test (v4)`
- **Proof Package Generated:** `2026-12-23 02:25:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `efd46eaeb67f9a05bec5e3d22c60c4a2f7b1a953014d27d11648dea108ee924b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:25:13 UTC** (signed by DigiCert, serial `0x7E691F0C2F98FB2973ECB3E62DF161BE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_frozen.pdf` | 928,856 | `e0b114e8f301ddfe5e075fdb90d4405e9ffa59bbd8a56c3f9564d85d5073ebe3` |
| `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4.tex` | 112,338 | `82fb3335fac733c2a7d252e7b07701ff3bcc353883ac25c82bcdc9979d61cdc1` |
| `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_source.zip` | 58,969 | `dad900410d1e1827b779e8487db09fd4c47108125ca9a35cfd2f3a4496193874` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `efd46eaeb67f9a05bec5e3d22c60c4a2f7b1a953014d27d11648dea108ee924b`) at **`2026-12-23 02:25:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_frozen.pdf.tsr` certifies `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_frozen.pdf` (SHA-256 `e0b114e8f301ddfe5e075fdb90d4405e9ffa59bbd8a56c3f9564d85d5073ebe3`) at **`2026-12-23 02:25:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `efd46eaeb67f9a05bec5e3d22c60c4a2f7b1a953014d27d11648dea108ee924b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_frozen.pdf.ots` certifies `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_frozen.pdf` (SHA-256 `e0b114e8f301ddfe5e075fdb90d4405e9ffa59bbd8a56c3f9564d85d5073ebe3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549378
- **GitHub:** https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549378`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_liu-2018-conjecture-two-pole-test (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_frozen.pdf` and `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
