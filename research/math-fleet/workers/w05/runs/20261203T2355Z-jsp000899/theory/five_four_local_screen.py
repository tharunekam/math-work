"""Necessary Eisenstein ramified/inert residue partitions for retained five-site loci."""
from itertools import product
from pathlib import Path
from sympy import Poly,symbols,QQ,ZZ
from classify_k5_three import edges,canonical_colors
import json

x,y,z=symbols('x y z')
def flags(w,colors):
    result=set()
    for p in product(range(colors),repeat=5):
        if len(set(p))==1 or p!=canonical_colors(p):continue
        store=[None]*4
        for k,(i,j) in zip(w,edges):
            d=int(p[i]!=p[j])
            if store[k] is None:store[k]=d
            if store[k]!=d:break
        else:result.add(tuple(store))
    return sorted(result)
def homogeneous(e,values):
    # Ratios reference label 0. Clear rational denominators and retain the
    # homogenization degree even when the reference value reduces to zero.
    p=Poly(e,x,y,z,domain=QQ).clear_denoms(convert=True)[1].primitive()[1]
    k=p.total_degree();a,b,c,d=values
    return sum(int(u)*a**(k-i-j-l)*b**i*c**j*d**l for (i,j,l),u in p.terms())
def main():
    f=Path(__file__).with_name('screen_five_four.jsonl')
    for row in map(json.loads,f.open()):
        for j,c in enumerate(row['retained_nonfinite_loci']):
            raw={p:flags(row['word'],3 if p==3 else 4) for p in (2,3)}
            possible={p:[u for u in us if all(homogeneous(poly,u)%p==0 for poly in c)] for p,us in raw.items()}
            print(json.dumps({'class_id':row['class_id'],'locus':j,'raw_partition_flags':raw,'specialized_flags':possible,'passes':all(possible.values())},sort_keys=True))
if __name__=='__main__':main()
