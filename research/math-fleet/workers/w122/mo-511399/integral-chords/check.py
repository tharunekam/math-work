import json
from fractions import Fraction as Q
from itertools import combinations,product
from math import isqrt
from pathlib import Path
from solve import solve
import subprocess

def direct(abc,xs):
    vals=[]
    for x in xs:
        z=1
        for a in abc:z*=1+a*x
        y=isqrt(z)
        if y*y!=z:return False
        vals.append(y)
    u,v,w=xs
    if len(set(xs))<3:return False
    return any((v-u)*(sgn*vals[2]-vals[0])==(w-u)*(sgm*vals[1]-vals[0]) for sgm,sgn in product((-1,1),repeat=2))

def main():
    text=subprocess.run(['./collisions','12','9'],text=True,capture_output=True,check=True).stdout
    _,models=solve(text.splitlines())
    recovered={(abc,tuple(xs)) for abc,rows in models.items() for xs,_ in rows if abc[2]<=40}
    oracle={(abc,xs) for a,b in combinations(range(1,13),2) for c in range(b+1,41) for abc in [(a,b,c)] for xs in combinations(range(1,10),3) if direct(abc,xs)}
    assert recovered==oracle
    controls=[]
    for v in range(1,101):
        u=4*v+1;b=4*v+4;c=(4*v+3)**2
        _,pts=solve([f'{v} {u} {u} 1 {b}'])
        assert (1,b,c) in pts
        controls.append((1,b,c))
    print(json.dumps({'independent_exhaustive_small_oracle':True,'positive_repeated_root_controls':len(controls)},indent=2))
if __name__=='__main__':main()
