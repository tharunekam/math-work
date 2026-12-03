# A343387 finite H1: actual official-checker evidence

The pinned unmodified official checker accepted the exact finite leaf oeis-a343387.R1.H1 in run [46388473429](https://github.com/tharunekam/open-math-agents/actions/runs/46388473429). Independent source and runtime audits passed. The theorem covers natural n from 0 through 300, with positive y and z. H2 and the full unbounded conjecture remain open here.

- Proof source S: d1ce5feac691bc05027cac9f436f42ef19c527b9.
- Workflow/request W: 976ae2509975fd507dd7bb7a1e9e404aa06d4092.
- Proof SHA-256: c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40.
- Actual proof and checker exits: zero; the exact root-qualified guard passed.
- Actual transitive axioms: Classical.choice, Quot.sound, propext; no sorryAx.

The hosted directory preserves all 23 original text artifact files, including the original SHA256SUMS. From hosted, run `sha256sum -c SHA256SUMS` to recheck the 22 listed payloads. The original ZIP is not duplicated; its authenticated digest and artifact ID remain in VERIFICATION_RECORD.json. The original root auditor is preserved as audit_a343387_original.py; its historical replay additionally expects that ZIP and the pinned comparison files named in the script.

The review directory contains the independent actual-runtime audit and authenticated retrieval bindings. These records establish hosted official-checker acceptance of source S. Catalog PR acceptance still requires its own recorded submission, exact-head checks, and merge.
