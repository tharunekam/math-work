#!/usr/bin/env python3
"""Arithmetic association and four-point witnesses only; no positive histogram scan."""
import hashlib,json,sys
from pathlib import Path
def ck(ok,msg):
    if not ok: raise ValueError(msg)
def gb(x):return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
raw=Path(sys.argv[1]).read_bytes();ck(gb(raw)=="6cd28c31a726d4e4937c9afb95e9ba5968e36ba5","restriction result mismatch")
inv=json.loads(raw)["inventory"]
n=28;k=7;M=(1<<n)-1;d=(1<<(2*k))+(1<<k)+1;e=pow(d,-1,M)
q=1<<14;poly=16427
def kmul(x,y):
    z=0
    while y:
        if y&1:z^=x
        y>>=1;x<<=1
        if x&q:x^=poly
    return z
def pw(x,e):
    z=1
    while e:
        if e&1:z=kmul(z,x)
        e>>=1;x=kmul(x,x)
    return z
w=pw(2,(q-1)//3);ck(w not in (0,1) and kmul(w,w)^w^1==0,"GF4 generator")
rows=[]
for name,start in (("Bracken-Leander",d),("inverse Bracken-Leander",e),("ordinary inverse",M-1)):
    orbit=[((1<<j)*start)%M for j in range(n)]; rep=min(orbit);j=orbit.index(rep)
    ck(len(set(orbit))==n and all(v.bit_count()==start.bit_count() for v in orbit),"wrong orbit")
    xs=[0,1,w,w^1];ck(len(set(xs))==4 and all(pw(x^1,rep)^pw(x,rep)==1 for x in xs),"four-point witness")
    rows.append({"name":name,"starting_exponent":start,"canonical_representative":rep,"canonicalizing_doublings":j,"binary_weight":start.bit_count(),"frobenius_orbit":orbit,"ordinary_D1_output_1_witness_in_GF14_subfield":xs})
ck(sorted(r["canonical_representative"] for r in rows)==inv["known_positive_reps_arithmetic_only"],"mismatch against candidate set")
ck(len({x["binary_weight"] for x in rows})==3,"nonseparation")
print(json.dumps({"schema_version":1,"target":"oeis-a401119","n":n,"k":k,"modulus":M,"inverse_identity":{"d":d,"e":e,"product":d*e,"one_plus_modulus_times":(d*e-1)//M},"rows":rows,"arithmetic_conclusion":"Three disjoint unit Frobenius orbits; a four-input D1 witness is attained by each. This program does not census or bound other fibers.","published_upper_bound":"Bracken-Leander, Finite Fields and Their Applications 16 (2010), DOI 10.1016/j.ffa.2010.03.001, Theorem 1: d=2^(2k)+2^k+1 on dimension 4k (k odd here). Inversion and Frobenius transport the bound to its inverse orbit. The ordinary inverse-function bound follows from x^2+x=1/b away from 0 and 1.","positive_histogram_computation":False,"lean_checker_receipt":False},indent=2))
