"""Cross-check the rectangular model before solving the five 470 by 316 complements."""
import json
from pathlib import Path
import sys

from rect_cp import solve

root = Path(__file__).resolve().parent
cases = json.loads((root / "bands.json").read_text())
controls = json.loads((root / "small-controls.json").read_text())
outdir = Path(sys.argv[1])
outdir.mkdir(parents=True, exist_ok=True)
with (outdir / "control-verdicts.jsonl").open("w", buffering=1) as out:
    for i, item in enumerate(controls):
        ks, w, h = item["ks"], item["w"], item["h"]
        value = solve(dict(side=[w,h], labels=ks, hints=[[k,0,0,k,k+1] for k in ks]),
                      seconds=20, workers=1, grid=7)
        actual = value["status"]
        expected = item["reference"]
        if (expected == "packing" and actual not in ("OPTIMAL", "FEASIBLE")) or (expected == "exhausted" and actual != "INFEASIBLE"):
            raise RuntimeError((i, ks, [w,h], expected, value))
        out.write(json.dumps(dict(index=i, expected=expected, **value))+"\n")
    for i, item in enumerate(cases):
        tiles = item["band"]
        value = solve(dict(side=[470,154], labels=[t[0] for t in tiles], hints=tiles),
                      radius=0, seconds=30, workers=1, grid=31)
        if value.get("replayedCells") != 470*154:
            raise RuntimeError(("physical band", i, value))
        out.write(json.dumps(dict(band=i+1, **value))+"\n")
print("Independently enumerated", len(controls), "small boards and replayed all five physical bands.", flush=True)
with (outdir / "unrestricted.jsonl").open("w", buffering=1) as out:
    for i, item in enumerate(cases):
        result = solve(item, seconds=180, workers=2, seed=314229+i, grid=45)
        out.write(json.dumps(dict(band=i+1, **result))+"\n")
        print("band", i+1, result["status"], result["branches"], "branches", flush=True)
