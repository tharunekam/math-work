# Replaying a signed-pencil interval

The frozen translated-plane census covers the 668 values in the direction-41 pencil that survived the 638,190-cell mask. The first twelve values have complete local and hosted-compatible results. Values 103 and 147 are impossible. The ten other values passed this first conditional translated-plane test. Their status is specific to this test.

The C++ exporter reconstructs the fixed point using bounded memory. For each successful union it records the plane, its established incident point, the two other points of the signed line, the direction and the prescribed sum. The Python checker independently replays every equality, compares the entire resulting set of newly incident points, checks saturation on all relevant lines, and runs the unmodified geometric matcher from source commit `0553b827175f20e9e4bdc7a508a6f27cead6ea6b`. The matcher tests every translated overlap it finds using at least one newly forced point of the left plane.

With this directory and its parent from the W102 branch, the following commands reproduce the full first twelve-root checker. Run them from the repository root on a little-endian host with Python 3 and a C++17 compiler. GitHub's checker is pinned to the precise prior sources in `request-638190.json`.

```sh
repo=$(pwd)
area="$repo/research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership"
run="$area/translated-work"
work=$(mktemp -d)
python3 "$area/prepare-membership-ledger.py" "$repo" "$work"
c++ -std=c++17 -O2 "$run/export-conditional-forest.cpp" -o "$work/export"
cd "$work"
set -- 103 104 115 123 124 126 142 144 145 147 153 154
./export "$@"
python3 "$run/verify-conditional-fixed-point.py" . "$area/translate-pencil-planes.py" \
    21992672548e716f1ff97bd59f97b0b71dfbe234192246a0743dd37d64e7b242 "$@"
python3 "$run/compact-translation-witnesses.py" . compact.json "$@"
python3 - <<'PY'
import json
from pathlib import Path
p = json.loads(Path("compact.json").read_text())
p["rows"] = [r for r in p["rows"] if not r.get("open")]
Path("positive.json").write_text(json.dumps(p, separators=(",", ":")) + "\n")
PY
python3 "$area/verify-pencil-membership.py" physical-6118.bin export.groups \
    native-initial.txt positive.json
```

The twelve-row audit covered 838,577 successful line-equality unions, 935,204 explicit saturation tests and 2,492 additional forced incidences. The independently compacted positive packet has SHA-256 `44b485d7b50d8dde95d1dacd5af738bc78eb0a7bafcf5e5757334d1d4099d0aa`. The first positive needs three recorded line implications and the second needs two. The absolute signed-orbit union after this interval is 638,196 cells. [Exact interval](https://github.com/tharunekam/math-work/commit/8d0665d61c37b5f17d5b500e48b802ab55b926c3) · [Per-root audit receipts](https://github.com/tharunekam/math-work/commit/1b592d47829a1f642a52a395d5aafc47457328fc) · [Human-readable three-point proofs](https://github.com/tharunekam/math-work/commit/a31cc32f7da022f89c0e08e3cff2044ea4d92d6e) · [Updated mask](https://github.com/tharunekam/math-work/commit/8b5dd99ddbb8b471509141b1fcd2791e907d211e).
