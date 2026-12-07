# Single-file positive-density verification

[Run 47279576129](https://github.com/tharunekam/math-work/actions/runs/47279576129), job 144861591697, succeeded at source `28221e7fc0db0d5e3c59468877f8ad8d6cb97c3a`, tree `3e7b9eddaeab80c133896753309a43bce8a7bbf6`.

The actual single-file source and audit exited 0 with zero errors. All 147 axiom reports passed. The unconditional density-existence and positive-density theorems each depend exactly on `propext`, `Classical.choice` and `Quot.sound`.

The original artifact 15815247752 is 75,551 bytes, SHA-256 `5653a9d15237c3d052989ca0e9fbdebf792e558581e1282a4d6f5b53d4490ab8`. Its 24 original members are preserved byte for byte in `raw/`. The receipt SHA-256 is `b5972e5f654de18a9c42eeaf01ebcf956d8f9cc7b81077364111dee2721cacd4`.

The independent review reconstructs all 36 modular proof bodies from the previously successful ZIP, verifies both exact original statements and every audit position/type/axiom report, and reproduces the base receipt parser and standalone wrapper byte for byte. It also records all 27 linter/deprecation warnings. `source-git-binding.json` binds all 45 source, checker and workflow inputs to the actual Git tree.

To replay the artifact inspection from the repository root, run:

```sh
python3 cleanup/issue84-divisor-density-proof-review/verification/verify-standalone-density-artifact.py
```

The script uses the archived evidence beside it and replays the receipt parsers in a temporary directory. It does not recompile Lean. Official catalogue checking, statement registration and canonical acceptance remain false in this research receipt.

