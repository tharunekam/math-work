"""Bind the two generated Lean modules to their nine original ordered donors."""
import argparse
import json
import re
from hashlib import sha256
from math import isqrt
from pathlib import Path


def audit(run):
    search = run / "search"
    bridges = run / "bridges"
    reference_path = search / "intermediate/horizon-4382.json"
    mixture = json.loads((search / "relaxations/horizon-4383-rational-mixture.json").read_text())
    raw = reference_path.read_bytes()
    if sha256(raw).hexdigest() != mixture["reference"]["sha256"]:
        raise ValueError("incorrect reference donor")
    base = set(json.loads(raw)["elements"])
    definitions = (bridges / "PackedMixtureDonors.lean").read_text()
    theorem = (bridges / "ZZOptimalMixture.lean").read_text()
    if len(mixture["members"]) != 9:
        raise ValueError("expected nine donors")
    rows = {}
    for i, member in enumerate(mixture["members"]):
        name = chr(65+i)
        support = sorted((base-set(member["remove"]))|set(member["add"]))
        m = re.search(r"private def values"+name+r" : List ℕ := \[([\d,\s]+)\]", definitions)
        if not m or list(map(int,m.group(1).replace(","," ").split())) != support:
            raise ValueError("incorrect support for donor "+name)
        m = re.search(r"private def square"+name+r" : ℕ := 0x([0-9a-f]+)", definitions)
        polynomial = sum(1 << (9*j) for j in support)
        if not m or int(m.group(1),16) != polynomial**2 or len(support)>=512:
            raise ValueError("incorrect packed square for donor "+name)
        set_support = set(support)
        for n, literal in re.findall(r"readRow donor"+name+r" (\d+) = (\d+)",theorem):
            n, literal = int(n), int(literal)
            count = sum(n-j in set_support for j in support)
            if count!=literal:
                raise ValueError(f"donor {name} row {n}: expected {count}, found {literal}")
            rows.setdefault(n,set()).add(name)
    expected={3933,4025,4029,4071,4115,4157,4164,4246,4282,4352,4377,4382}
    if set(rows)!=expected or any(len(names)!=9 for names in rows.values()):
        raise ValueError("incomplete critical row coverage")
    for n in expected:
        k = (n+1).bit_length()-1
        r = isqrt(k-1)+1
        for symbol,val in (("lowerBand",2*(k-r)),("upperBand",2*(k+r))):
            if re.search(rf"{symbol} {n} = {val}\b",theorem) is None:
                raise ValueError("incorrect band endpoint")
    print("Nine ordered donor supports, nine exact packed squares, 108 critical row counts and 24 endpoints agree.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run",type=Path)
    audit(parser.parse_args().run)
