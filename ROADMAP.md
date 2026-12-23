<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Roadmap (`ROADMAP.md`)

## Shipped (`v1.0.0` / `v1.0.1` / `v1.1.0` / `v2.0.0`)

- Zero-Mathlib Lean 4.35.0 formalization of all **38 theorems** & bi-directional ring-equivalence bridges (`T1`–`T9`, closing `O2` and `O3`, upgrading `R3` to Tier-1, proving char-$p$ 3-access breakdown & Ben-Or–Cleve `NCRing`, and certifying quantum catalytic phase kickback & Clifford-hierarchy separation) plus concrete `0 ≠ 1` `NonVacuity` witnesses (19 core modules, 14,160 lines, max 1,511 lines; plus standalone zero-import `PalomarChallenge.lean` [369 lines, 23 theorems] and `PalomarSolution.lean` [1,068 lines]; 40 audited declarations), passing 5 distinct locally reproducible kernel implementations across 6 runs (`lean`, `leanchecker --fresh`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin 0.4.19`).
- Exact-arithmetic computational suite (`exp1`–`exp5`), `pytest` + Hypothesis property/metamorphic tests + mutant-killing tests + brute-force & second-encoder differential SAT audits + 8/8 archived & verified CaDiCaL 2.1.2 LRAT UNSAT proofs (`18,932` steps).
- 4 deterministic vector PDF figures, 20-page frozen AMS-LaTeX white paper + clean-room `dist/arxiv_submission.tar.gz`, 100% REUSE 3.3 SPDX coverage, and cryptographically verified DigiCert RFC 3161 + OpenTimestamps provenance (`provenance/`).
- **Confirmed Live Public Releases & Archival Mirrors:** Published `https://github.com/0thernes/catalytic-register-frontiers` with 100.0% Build Standard v1.2.0 score (`62/62`), green Linux & Windows CI + Sigstore SLSA attestations, live GitHub Pages Blueprint (`https://0thernes.github.io/catalytic-register-frontiers/`), live Palomar Registry entry [`PALOMAR-2026-11-26-000004`](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000004&version=1) (`v1`, pinned to commit `1a92f47`, `✓ ORCID record checked`, `No problems identified`), Zenodo Concept DOI `10.5281/zenodo.24517198` (prior `v1.0.1` Version DOI `10.5281/zenodo.24517199`), Software Heritage snapshot `swh:1:snp:f960eeda6f145e54c0ac52538ace866a16e24085`, ORCID `0009-0006-8168-9648` work link, and `0thernes-research-archive` record `0TH-2026-010`.

## Planned & In-Progress External Credibility Steps

1. **Palomar Registry `v2` Update (Optional Follow-Up):** `PALOMAR-2026-11-26-000004` `v1` (commit `1a92f47`) is live and verified; optionally submit a `v2` revision under `PALOMAR-2026-11-26-000004` reflecting the corrected title and `v1.1.0` formal-series completeness theorems (`T1sc`/`T1esc`).
2. **Community & Peer Scrutiny:** Lean Zulip outreach (`#new members` → `#maths`) posted; remaining external steps are independent reproduction on a second clean machine (updating [`REPLICATION.md`](REPLICATION.md)), completing arXiv (`cs.CC`, `math.CO`, `cs.LO`) and HAL preprint deposits (IDs not yet assigned), and formal peer-reviewed journal submission.

## Open Mathematical Frontiers (Tier-4; `O2` and `O3` Closed in `v2.0.0`)

- **O1 (OPEN):** Uniform proof of $D_{r,\mathbb{Q}}^{\mathrm{pass}}(2m) \ge (r - 1)(2m - 2) + 1$ for all $r \ge 3, m \ge 2$ and matching char.-0 upper bounds for $r \ge 3$.
- **O2 (CLOSED in `v2.0.0` by `T6`):** Shattered! `prog4r_6call_x13` achieves $x^{13} \in \mathrm{RP}_R^{\mathrm{pass}}(4, 6)$ ($\log_{13} 6 \approx 0.69856 < 0.70 < \log_7 4$).
- **O3 (CLOSED in `v2.0.0` by `T5`):** Complete feasibility characterization over every $\mathbb{F}_{p^e}$ (`T5a`) and subgroup collapse (`T5b`, `T5c`); exact minimum non-subgroup access count $t_{\min}(d)$ stays open.
- **O4 (OPEN):** Boyar–Find open question (TCS 2018) and Morse's $n = 5$ binary polynomial multiplication program (`arXiv:2608.30238`).
- **O5 (OPEN):** Vinciguerra (`arXiv:2609.18692`, Sec. 6) Question 1 ($D_{r,K}^{\mathrm{pass}}(4) > 2r - 1$ over char. 0).
