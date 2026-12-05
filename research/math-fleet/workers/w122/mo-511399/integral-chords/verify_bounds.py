import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import subprocess
from bounds import intervals
def F(u,v,w,t,s,r):
    return (u*v+u*w+v*w-t*s-t*r-s*r)**2-4*(u+v+w+t+s+r)*(u*v*w+t*s*r)
def main():
    triples=list(combinations(range(1,11),3))
    expected=set()
    for u,v,w in triples:
        for a,b in combinations(range(1,20),2):
            t,s=Fraction(1,a),Fraction(1,b)
            if F(u,v,w,t,s,0)>0 and F(u,v,w,t,s,s)<0:expected.add((u,v,w,a,b))
    got={(u,v,w,a,b) for u,v,w,a,lo,hi in intervals(0,triples) if a<20 for b in range(lo,min(hi,20))}
    assert got==expected
    control=[tuple(map(int,l.split())) for l in Path('larger.tsv').read_text().splitlines()]
    data=''.join(f'{u} {v} {w} {a} {b} {b+1}\n' for u,v,w,a,b in control)
    data+=''.join(f'{u} {v} {w} {a} {max(1,b-900)} {b+2100}\n' for u,v,w,a,b in control[:32])
    run=subprocess.run(['./fastfilter'],input=data,text=True,capture_output=True,check=True)
    rows={tuple(map(int,l.split())) for l in run.stdout.splitlines()}
    assert set(control)<=rows
    print(json.dumps(dict(exact_fraction_input_triples=len(triples),bracket_matches=len(got),
        direct_modular_controls=len(control),word_sieve_intervals=32),indent=2))
if __name__=='__main__':main()
