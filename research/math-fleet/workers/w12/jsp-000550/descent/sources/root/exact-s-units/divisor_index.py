"""Exact index of the entire sampled principal-divisor image in its hyperplane."""
from pathlib import Path
from fractions import Fraction
from functools import reduce
from collections import Counter
from math import gcd,prod
import json,sys,subprocess
P=Path(__file__).resolve().parent
B=P.parents[1]/'search2/ratio2-steinberg-arithmetic/projected-units'
rr=[json.loads(x) for x in (B/'divisor_rows.jsonl').read_text().splitlines()]
rows={i:dict(r[3]) for i,r in enumerate(rr) if r[:2]!=[4877,1]}
orig=[v.copy() for v in rows.values()];names=list(rows)
D=Fraction(1);pc=[]
while rows:
 cnt=Counter(j for row in rows.values() for j in row)
 *_,j,i=min(((len(row)-1)*(cnt[j]-1),abs(a).bit_length(),cnt[j],len(row),j,i) for i,row in rows.items() for j,a in row.items() if a%2)
 row=rows.pop(i);a=row[j];pc.append(j);D*=abs(a)
 for idx,other in tuple(rows.items()):
  if j not in other:continue
  b=other[j];new={k:a*x for k,x in other.items()}
  for k,x in row.items():new[k]=new.get(k,0)-b*x
  new={k:x for k,x in new.items() if x};g=reduce(gcd,new.values());assert g%2
  D*=Fraction(g,abs(a));rows[idx]={k:x//g for k,x in new.items()}
free=[j for j in range(589) if j not in pc];old=json.loads((P/'discovery.json').read_text());assert free==old['free_columns']
dd=json.loads((P/'short-discovery.json').read_text())['free_lattice_index']
assert D.denominator==1 and int(D)%dd==0
print(json.dumps(dict(columns=589,rank=570,pivot_determinant_absolute=int(D),free_coordinate_index=dd,sampled_divisor_lattice_index=int(D)//dd,pivot_columns=pc),separators=(',',':')))
