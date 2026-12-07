"""Reproduce the horizon-twelve exchange and increasing modular-lift completion."""
import argparse
import hashlib
import json
from pathlib import Path


def reconstruct(base_path, parameters):
    raw = base_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != parameters["base_sha256"]:
        raise ValueError("Incorrect starting ruler")
    original = set(map(int, raw.split()))
    removed = set(parameters["remove"])
    inserted = set(parameters["insert"])
    if not removed <= original or not original.isdisjoint(inserted):
        raise ValueError("Invalid exchange")
    retained = sorted((original - removed) | inserted)
    limit = parameters["limit"]
    occupied = bytearray((2*limit)//8 + 1)
    marks = []
    def put(x):
        if x > limit:
            raise ValueError("Input mark exceeds completion window")
        d = 2*x
        if occupied[d//8] & (1 << (d%8)):
            return False
        for y in marks:
            t = x+y
            if occupied[t//8] & (1 << (t%8)):
                return False
        for y in marks:
            t = x+y
            occupied[t//8] |= 1 << (t%8)
        occupied[d//8] |= 1 << (d%8)
        marks.append(x)
        return True
    for x in retained:
        if not put(x):
            raise ValueError(f"Invalid exchange at {x}")
    p = parameters["prime"]
    period = p*(p-1)
    residues = sorted((parameters["multiplier"]*(j+(p-1)*((j-pow(parameters["generator"],j,p))%p))
                       - parameters["rotation"])%period for j in range(p-1))
    for offset in range(0,limit+1,period):
        for r in residues:
            if offset+r > limit:
                break
            put(offset+r)
    if len(marks) < parameters["count"]:
        raise ValueError("Completion missed the target length")
    return sorted(marks)[:parameters["count"]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base",type=Path)
    parser.add_argument("parameters",type=Path)
    args = parser.parse_args()
    params = json.loads(args.parameters.read_text())
    for a in reconstruct(args.base,params):
        print(a)
