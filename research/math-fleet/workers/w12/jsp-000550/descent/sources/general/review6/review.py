"""Cross-check the signed septenary fibers in an independently chosen odd model."""
import ast
import itertools
import json
import pathlib
import subprocess
import sys
from fractions import Fraction
from functools import reduce
from operator import xor
from tempfile import TemporaryDirectory

base = pathlib.Path(__file__).resolve().parent
centers = subprocess.check_output([sys.executable, base / "centers.py"], text=True)
with TemporaryDirectory() as d:
    src = pathlib.Path(d) / "odd.gp"
    src.write_text(centers + (base / "odd7.gp").read_text())
    run = subprocess.run([sys.argv[1], "-q", "-s", "750M", src], check=True,
                         capture_output=True, text=True)
assert not run.stderr, run.stderr
lines = [(s.split(" ", 1)[0], ast.literal_eval(s.split(" ", 1)[1]))
         for s in run.stdout.splitlines()]
assert lines[:2] == [("ORDERS", [0,4]), ("GLOBAL", [1,16,22,36,22,12])]
rows = [v for lab,v in lines[2:] if lab=="LOCAL"]
assert len(rows)==len(lines)-2==14
G=[(a%4,(a//16)%4) for a in lines[1][1]]
image={(a%4,(a//16)%4) for _,a in rows}
pts=[(-1,21),(1,15),(-2,6),(2,42),(Fraction(-1,2),Fraction(141,8))]
def mod3(x):
    a=Fraction(x)
    return a.numerator*pow(a.denominator,-1,3)%3
tern=[]
for t,z in pts:
    assert z**2==9*t**6+96*t**5-300*t**3+96*t+324
    s=mod3(Fraction(z,3))
    tern.append((s if s==1 else -1,0) if mod3(t)==2 else (0,-s if s==1 else 1))
tern.append((0,0))
assert tern==[(1,0),(0,1),(0,1),(-1,0),(0,-1),(0,0)]
def coord(vec, basis):
    return tuple(sum(w*b for w,b in zip(vec,cs))%4 for cs in zip(*basis))
counts={k:[0,0,0,0] for k in [0,3,40,43]}
for v in itertools.product(range(4),repeat=6):
    m=reduce(xor,(g for g,w in zip((21,2,58,5,57,0),v) if w&1),0)
    if m not in counts: continue
    a=coord(v,tern)==(0,0)
    b=coord(v,G) in image
    for i,n in enumerate((True,a,b,a and b)): counts[m][i]+=n
assert [counts[m][-1] for m in counts]==[32,32,0,32]
assert [0,2,34,35] in [v for v,g in rows if g==13]
print(json.dumps(dict(septenary_cells_and_coordinates=rows,global_coordinates=G,
                      ternary_coordinates=tern,intersection_counts=counts),indent=2))
