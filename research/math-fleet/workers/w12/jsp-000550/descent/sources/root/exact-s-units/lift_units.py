#!/usr/bin/env python3
"""Lift the supplied parity cycles to literal integer relations on every outside ideal."""
from pathlib import Path
import json,math,collections,functools,hashlib,time
from fractions import Fraction
P=Path(__file__).resolve().parent
inputs=P.parents[1]/'search2/ratio2-steinberg-arithmetic/projected-units'
def load(n):return json.loads((inputs/n).read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
fn=['principals.jsonl','divisor_rows.jsonl','units.json'];pinned={n:sha(inputs/n) for n in fn}
rr=list(map(json.loads,(inputs/fn[1]).read_text().splitlines()));witnesses=load('units.json')['kernel_hex_and_projected_characters_22717_25873']
n=589;assert len((inputs/fn[0]).read_text().splitlines())==n and len(rr)==571
rows={i:dict(r[3]) for i,r in enumerate(rr)};assert all(len(d)==len(rr[i][3]) for i,d in rows.items())
i1=next(i for i,v in enumerate(rr) if v[:2]==[4679,18]);i2=next(i for i,v in enumerate(rr) if v[:2]==[4877,1])
assert rows[i1]==rows[i2] and rows[i2];del rows[i2]
pivots=[];maxbits=0
while rows:
 cnt=collections.Counter(j for row in rows.values() for j in row)
 opts=(( (len(row)-1)*(cnt[j]-1),abs(a).bit_length(),cnt[j],len(row),j,i) for i,row in rows.items() for j,a in row.items() if a%2)
 _,_,_,_,j,i=min(opts)
 row=rows.pop(i);a=row[j];pivots.append((j,a,{k:b for k,b in row.items() if k!=j}))
 for idx,other in tuple(rows.items()):
  if j not in other:continue
  b=other[j];new={k:a*x for k,x in other.items()}
  for k,x in row.items():new[k]=new.get(k,0)-b*x
  new={k:x for k,x in new.items() if x}
  assert j not in new and new
  g=functools.reduce(math.gcd,new.values());assert g%2
  rows[idx]={k:x//g for k,x in new.items()}
  maxbits=max(maxbits,max(abs(x).bit_length() for x in rows[idx].values()))
assert len(pivots)==570
free=sorted(set(range(n))-{j for j,a,row in pivots});assert len(free)==19
out=[];masks=[]
for mask0,c0,c1 in witnesses:
 mask=int(mask0,16);masks.append(c0|(c1<<36))
 sol={j:Fraction(mask>>j&1) for j in free}
 for j,a,row in reversed(pivots):sol[j]=-sum((x*sol[k] for k,x in row.items()),Fraction())/a
 den=math.lcm(*(v.denominator for v in sol.values()));assert den%2
 z=[int(den*sol[j]) for j in range(n)];g=functools.reduce(math.gcd,z);assert g and g%2;z=[v//g for v in z]
 assert sum((v%2)<<i for i,v in enumerate(z))==mask
 assert all(sum(v*z[j] for j,v in pairs)==0 for p,idx,f,pairs in rr)
 out.append(dict(exponent_pairs=[[i,v] for i,v in enumerate(z) if v],source_parity_mask=mask0,probe_characters=[c0,c1]))
piv={}
for row in masks:
 while row and row.bit_length() in piv:row^=piv[row.bit_length()]
 assert row;piv[row.bit_length()]=row
assert len(piv)==19
packet=dict(schema='Zero-based exponents in the order of projected-units/principals.jsonl; negative exponents mean reciprocals.',source_sha256=pinned,units=out)
(P/'integer_units.json').write_text(json.dumps(packet,separators=(',',':'))+'\n')
print(json.dumps(dict(principals=n,outside_prime_ideal_rows=len(rr),odd_pivots=len(pivots),free_columns=free,exact_unit_products=len(out),independent_projected_residue_rank=len(piv),largest_absolute_exponent=max(abs(v) for x in out for _,v in x['exponent_pairs']),nonzero_exponent_counts=[len(x['exponent_pairs']) for x in out],largest_intermediate_bits=maxbits,source_sha256=pinned,integer_units_sha256=sha(P/'integer_units.json')),indent=2))
