"""Rebuild the first, independent C++ exact-energy enumeration and compare every tagged leaf."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("data",type=Path)
parser.add_argument("energies",type=int,nargs="*",default=list(range(56,72,2)))
args=parser.parse_args()
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix="w853-graph53-") as tmp:
    binary=Path(tmp)/"enum"
    subprocess.run(["c++","-O2","-std=c++17",str(here/"independent-enumerator53.cpp"),"-o",str(binary)],check=True)
    chosen=json.loads((here/"order53-selections.json").read_text())
    for L in args.energies:
        assert L in range(56,72,2)
        feat=json.loads((args.data/f"static-features-{L}.json").read_text());C=feat["features"];T=feat["tests"];D=chosen[str(L)]["directions"];n=53;k=len(T[0])
        assert all(len(x)==k for x in T+D)
        inp=[f"{n} {L} {k}"]
        for i in range(1,n):
            for j in range(1,n): inp.append(" ".join(map(str,C[i][j] or [0]*k)))
        inp.append((args.data/f"rewards-{L}.txt").read_text().strip())
        inp.append(f"{len(T)} {len(D)}")
        for x in T+D: inp.append(" ".join(map(str,x)))
        z=subprocess.run([str(binary),"120000","90000000"],input=("\n".join(inp)+"\n").encode(),capture_output=True,check=True)
        assert z.stdout==(args.data/f"enum-{L}.out").read_bytes()
        assert z.stderr==(args.data/f"enum-{L}.log").read_bytes()
        print(L,z.stderr.decode().strip(),flush=True)
