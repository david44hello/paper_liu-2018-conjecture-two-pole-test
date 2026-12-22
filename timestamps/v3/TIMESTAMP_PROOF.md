# Cryptographic Timestamp Proof — paper_liu-2018-conjecture-two-pole-test (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_liu-2018-conjecture-two-pole-test (v3)`
- **Proof Package Generated:** `2026-12-22 15:49:05 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e9873cddabb2b20cbd86736704f05af44d0170e279c83cd33b248701afb80a93`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:48:59 UTC** (signed by DigiCert, serial `0x1C387A8BD23ACC0B750E3E79C4E1505E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.pdf` | 929,443 | `2624c56d6b6c91df42c738b3623bf37b1b1094d30406cae3a35f16623e866836` |
| `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.tex` | 112,122 | `2021cb4b194104a984fedef7e06e6e80bd24c3386abfdc4e326d0b184e0b88a6` |
| `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3_source.zip` | 58,937 | `21c404d8b606382a3fa5202edf5d0209d78876279348e6d69b30217970cd4d9c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e9873cddabb2b20cbd86736704f05af44d0170e279c83cd33b248701afb80a93`) at **`2026-12-22 15:48:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.pdf.tsr` certifies `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.pdf` (SHA-256 `2624c56d6b6c91df42c738b3623bf37b1b1094d30406cae3a35f16623e866836`) at **`2026-12-22 15:48:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e9873cddabb2b20cbd86736704f05af44d0170e279c83cd33b248701afb80a93`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.pdf.ots` certifies `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.pdf` (SHA-256 `2624c56d6b6c91df42c738b3623bf37b1b1094d30406cae3a35f16623e866836`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25533034
- **GitHub:** https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25533034`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_liu-2018-conjecture-two-pole-test (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.pdf` and `Goel_two_pole_test_Liu_2018_conjecture_Bergman_projection_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
