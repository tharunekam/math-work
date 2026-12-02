# Transfer verification — 2026-12-02

The recovered original Python files were executed in the local tool container during the private-repository transfer. No target-specific search or Lean check was attempted.

- Solver: `cd solver && python -m unittest discover -v` — 37 tests, exit 0 (4.063 s).
- Guard: `cd guard && python -m unittest discover -v` — 14 tests, exit 0 (0.097 s).
- Published examples: original `verify_published.py --output examples-rerun.json` — exact agreement with prior JSON; SHA-256 `85fb13349bb90d274346eb46fec3e2b40e359d6ffd959ebfcd25c422e9005fd3`.
- Published table: original audit script — 90/90 entries, 368 witness triples, no mismatches; Git blob `49748349b62446fd735e780f17dcc91fe2163d5e`.
- Original exact Python calibration scripts and reconstructed deterministic JSON files are included. The portable audit script differs only by replacing the historical absolute archive path and its recomputed hash with the recorded historical SHA-256; it does not pretend to rehash an unavailable archive.
- Synthetic fixture N=197 is for (2,3,1,0,0), not the prize form. It has 39 admissible pairs, 36 proper residual-divisor witnesses and 3 square-divisor witnesses.

Historical aggregate tests: 4,832 certificate cases (2,217 accepted, 2,615 rejected), 120 eager CSP families (51 solved), 160 lazy families (60 solved), 2,000 periodic cases (1,094 covered), 1,500 symbolic cases (958 covered), 600 bounded reference windows and 1,600 segmented windows. These are validation of generic tooling, not mathematical resolution of A304122.

The new repository is a research handoff. Neither canonical proof acceptance nor mathematical progress beyond prior conditional methods is claimed.
