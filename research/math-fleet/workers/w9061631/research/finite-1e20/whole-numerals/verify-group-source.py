"""Audit every actual Lean conductor and residue against the pinned JSON fixture.

Usage: python verify-group-source.py fixture.json candidate.lean [candidate.lean ...]
"""
import hashlib
import json
import re
import sys
from pathlib import Path

GROUP = re.compile(r"private def group([0-9]+) : Group := ⟨([0-9]+),(0x[0-9a-f]+),\[([^\n]+?)\]⟩")
WITNESS = re.compile(r"⟨([0-9]+),([0-9]+),([0-9]+)⟩")

def object_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest()

def audit(path, fixtures):
    raw = path.read_bytes()
    found = {}
    incidence_count = 0
    for name, modulus, mask, witnesses_text in GROUP.findall(raw.decode()):
        q = int(modulus)
        assert int(name) == q and q not in found
        witnesses = {tuple(map(int, row)) for row in WITNESS.findall(witnesses_text)}
        actual = int(mask, 16)
        rows = fixtures[q]
        assert actual == sum(1 << i for i in {r for r,_ in rows}), (path, q)
        for u, (encoded_modulus, r, s, t) in rows:
            v = 5*r*s*t-1
            assert v == encoded_modulus and (r,s,t) in witnesses
            assert r*s*t>0 and 108 < v and 108*5*s*s*t <= (v-108)*2241206
            assert (r*(278460*u+1)+s) % v == 0
            assert (r*278460*q) % v == 0
            incidence_count += 1
        found[q] = len(rows)
    assert set(found) == set(fixtures)
    return {"file":str(path),"bytes":len(raw),"git":object_id(raw),"sha256":hashlib.sha256(raw).hexdigest(),
        "conductors":len(found),"witnessedKResidues":incidence_count}

def main(args):
    fixture = Path(args[0]).read_bytes()
    assert object_id(fixture) == "e162822112ab0fdbd33f63186889384d7b800bb1"
    cases = {g["m"]:g["rows"] for g in json.loads(fixture)["groups"]}
    print(json.dumps([audit(Path(p), cases) for p in args[1:]], indent=2))

if __name__ == "__main__":
    main(sys.argv[1:])
