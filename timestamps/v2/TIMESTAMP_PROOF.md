# Cryptographic Timestamp Proof — paper_berkovich-trees-wronskian-models (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_berkovich-trees-wronskian-models (v2)`
- **Proof Package Generated:** `2026-12-23 14:19:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `869ee8025418f2f75e4cea0c69ac10312c0b214a7aad9b434c93ef5ed07a2c1e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:19:11 UTC** (signed by DigiCert, serial `0x1C2DCA7634BCEBC7E66FD5006CFB450B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `berkovich_trees_wronskian_models_v2_frozen.pdf` | 766,764 | `70dc9539a8f2f2ace74b0678fa95859b83b0758e5439ea53a752ad925a372b25` |
| `berkovich_trees_wronskian_models_v2_source.zip` | 41,575 | `cc13368143826b0a550ab2aa59f20afa3be61363ecdc6ab5f570a9c75fea8b39` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `869ee8025418f2f75e4cea0c69ac10312c0b214a7aad9b434c93ef5ed07a2c1e`) at **`2026-12-23 14:19:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `berkovich_trees_wronskian_models_v2_frozen.pdf.tsr` certifies `berkovich_trees_wronskian_models_v2_frozen.pdf` (SHA-256 `70dc9539a8f2f2ace74b0678fa95859b83b0758e5439ea53a752ad925a372b25`) at **`2026-12-23 14:19:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `869ee8025418f2f75e4cea0c69ac10312c0b214a7aad9b434c93ef5ed07a2c1e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `berkovich_trees_wronskian_models_v2_frozen.pdf.ots` certifies `berkovich_trees_wronskian_models_v2_frozen.pdf` (SHA-256 `70dc9539a8f2f2ace74b0678fa95859b83b0758e5439ea53a752ad925a372b25`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568238
- **GitHub:** https://github.com/david44hello/paper_berkovich-trees-wronskian-models/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25568238`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_berkovich-trees-wronskian-models/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_berkovich-trees-wronskian-models`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `berkovich_trees_wronskian_models_v2_frozen.pdf` and `berkovich_trees_wronskian_models_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
