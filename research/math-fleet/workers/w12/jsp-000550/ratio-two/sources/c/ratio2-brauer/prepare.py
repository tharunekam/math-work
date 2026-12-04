"""Extract exact algebraic unit coordinates and discard surplus numerical root digits."""
import ast
import json
from pathlib import Path
import sys
raw={}
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.startswith('DATA '):
        continue
    name,f,disc,signature,h,w,torsion,units,digits,centers=ast.literal_eval(line[5:])
    keep=320
    factor=10**(digits-keep)
    raw[name]=dict(poly=f,disc=disc,signature=signature,provisional_class_number=h,
                   torsion_candidate=torsion,units=units,root_digits=keep,
                   centers=[[x//factor,y//factor] for x,y in centers])
assert set(raw)=={'point','outer','ten','pair','matching'}
print(json.dumps(raw,indent=1))
