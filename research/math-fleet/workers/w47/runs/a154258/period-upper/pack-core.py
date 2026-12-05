"""Pack the exact sampled residue-equivalence partitions for the C++ verifier."""
import importlib.util
import json
from pathlib import Path
import struct
import sys

root = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("verify_core", root / "verify-core.py")
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)
receipt = json.loads(Path(sys.argv[1]).read_text())
table = json.loads((root / receipt["table"]).read_text())
periods = {int(p): t for p, t in table["periods"]}
primes = list(map(int, receipt["core"]))
count = receipt["samples"]
assert 0 < count < 65536
selection=receipt.get("restricted_pairs")
pool=selection["pool"] if selection else count
s,t=verifier.pair_sample(pool, receipt["parity"], receipt["seed"])
if selection:
    period=selection["period"]
    cells={tuple(pair) for pair in selection["cells"]}
    chosen=[i for i,(u,v) in enumerate(zip(s%period,t%period)) if (int(u),int(v)) in cells][:count]
    assert len(chosen)==count
    s,t=s[chosen],t[chosen]
with open(sys.argv[2], "wb") as out:
    out.write(struct.pack("<II", count, len(primes)))
    for prime in primes:
        labels, width = verifier.residue_labels(prime, periods[prime], s, t)
        assert 1 <= width <= count and labels.min() == 0 and labels.max() < width
        out.write(struct.pack("<I", width))
        out.write(labels.astype("<u2").tobytes())
