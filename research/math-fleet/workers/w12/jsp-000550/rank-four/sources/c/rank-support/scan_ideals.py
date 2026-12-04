"""Run the residue prefilter on reduced bases of fractional ideals."""
import ast
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

data,binary,bound=sys.argv[1:]
bases={}
rows=defaultdict(list)
for line in Path(data).read_text().splitlines():
    if line.startswith("IDEAL "):
        i,n,h,den,cols=ast.literal_eval(line[6:])
        bases[i]=(n,h,den,cols)
    if line.startswith("F "):
        i,*row=ast.literal_eval(line[2:])
        rows[i].append(" ".join(map(str,row)))
seen=set()
for i,(n,h,den,cols) in bases.items():
    result=subprocess.run([binary,bound,"1"],input="\n".join(rows[i])+"\n",text=True,
                          capture_output=True,check=True)
    for raw in result.stdout.splitlines():
        _,v=ast.literal_eval(raw)
        xx=tuple(Fraction(sum(v[j]*cols[j][k] for j in range(6)),den) for k in range(6))
        if xx not in seen:
            seen.add(xx)
            from math import lcm
            d=lcm(*(t.denominator for t in xx))
            print(json.dumps([d,[int(x*d) for x in xx]]),flush=True)
    print("ideal",i,"norm",n,"index",h,"distinct candidates",len(seen),file=sys.stderr,flush=True)
