import argparse,json,sys
from fractions import Fraction as F
from pathlib import Path
from rational_rectangles import inverse
from rational_subgroup_origins import solve
p=argparse.ArgumentParser()
p.add_argument('file',type=Path);p.add_argument('mode',choices=['rectangle','group'])
p.add_argument('--threshold',type=int,default=3);p.add_argument('--depth',type=int,default=2)
p.add_argument('--min',type=int,default=6);a=p.parse_args()
for ln in a.file.open():
    label,raw,ns=json.loads(ln)
    if len(ns)<a.min:continue
    abc=tuple(map(F,raw));marks=tuple(map(F,ns))
    if a.mode=='group':
        result=solve(label,abc,marks,a.depth)
    else:
        result=dict(label=label,source=raw,seeds=len(marks),
                    **inverse((),(),a.threshold,marked_rows=[(abc,marks)]))
    print(json.dumps(result,separators=(',',':')),flush=True)
