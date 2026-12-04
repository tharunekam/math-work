"""Independently recompute the published finite witness. Run beside the JSON."""
import json
from pathlib import Path

v = json.loads(Path(__file__).with_name("compact256-100.json").read_text())
a, b = ({tuple(p) for p in v[k]} for k in ("a", "b"))
assert len(a) == len(b) == 256 and a.isdisjoint(b)
spect = {(x-u)**2 + (y-vv)**2 for x,y in a for u,vv in b}
assert sorted(spect) == v["squared"] and len(spect) == 100 and max(spect) == 641
odd = {i*i+j*j for i in range(26) for j in range(26) if (i+j) % 2 == 1 and i*i+j*j <= 641}
assert sorted(odd-spect) == v["missingRepresentedBelowMax"] == [613,617,637]
print("256+256 disjoint; 65536 pairs; 100 distances; max squared distance 641")
