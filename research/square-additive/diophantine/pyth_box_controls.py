"""Cross-check both finite-field sieve branches against all exact small-box points, with planted nontrivial survivors."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json,math,subprocess
from pathlib import Path
from exotic_d1 import root
from exotic_elliptic import plus
from pyth_elliptic_box import modpoint,prime_data,rational_multiple,testmod
from transpose_search import rational_square

def main():
    pa=argparse.ArgumentParser(description=__doc__);pa.add_argument('--source',type=Path,required=True);pa.add_argument('--binary',type=Path,required=True);pa.add_argument('--out',type=Path,required=True)
    o=pa.parse_args();ch=json.loads(o.source.read_bytes())['charts'][0];legs=list(map(F,ch['five_legs'][1:]));rows=list(map(F,ch['four_legs'][1:]))
    x,y=legs[:2];m=y/x;A=1+m*m;B=m*m;base=[]
    for r in rows:
        X=(r/x)**2;Y=root(X)*root(X+1)*root(X+B);base.append((X,Y))
    vec=(2,-3,4);height=4
    def point(v):
        T=None
        for n,P in zip(v,base):T=plus(T,rational_multiple(P,n,A,B),A,B)
        return T
    primes=[p for p in range(11,950) if all(p%j for j in range(2,math.isqrt(p)+1))]
    proofs=[]
    for shifted,branch in [(False,0),(False,1),(True,0),(True,1)]:
        drift=plus(base[0],base[1],A,B) if shifted else None
        vec=(-2,3,-4) if shifted else (2,-3,4)
        T=plus(point(vec),drift,A,B);assert T and T[0]>0
        X=B/T[0] if branch else T[0];r=root(X)
        extra=[r*F(3,4),r*F(5,12)]
        data=prime_data((m,x,extra,base,None,None),primes,17)
        pay=['0 17']
        for p,m2,aa,bb,gs in data:
            pts=gs+[modpoint(drift,p)] if shifted else gs
            pay.append(' '.join(map(str,[p,m2,aa,bb,*[z for P in pts for z in ((-1,0) if P is None else P)]])))
        raw=subprocess.check_output([o.binary.resolve(),str(height),*(['--coset'] if shifted else [])],input=('\n'.join(pay)+'\n').encode())
        seen=set()
        for ln in raw.decode().splitlines():
            ty,*v=ln.split();v=list(map(int,v))
            if ty=='pass':seen.add((tuple(v[1:4]),v[4]))
        expected=set();actual_mathematical=set();n=0
        for a in range(-height if shifted else 0,height+1):
            for b in range(-height,height+1):
                for c in range(-height,height+1):
                    v=(a,b,c)
                    if not shifted and v<=(0,0,0):continue
                    n+=1;S=plus(point(v),drift,A,B)
                    for k in range(2):
                        if testmod(v,k,data,drift):expected.add((v,k))
                        if S is None or S[0]<=0:continue
                        Z=B/S[0] if k else S[0]
                        if rational_square(Z) and all(rational_square(Z+t*t) for t in extra):actual_mathematical.add((v,k))
        assert seen==expected and actual_mathematical<=seen and (vec,branch) in actual_mathematical
        proofs.append(dict(shifted=shifted,branch=branch,planted_coefficients=vec,exact_vectors=n,exact_survivors=len(actual_mathematical),native_survivors=len(seen),other_two_normalized_legs=list(map(str,extra)),sha256=sha256(raw).hexdigest()))
    out=dict(source_sha256=sha256(o.source.read_bytes()).hexdigest(),checks=proofs);o.out.write_text(json.dumps(out,indent=2)+'\n');print([(x['branch'],x['exact_vectors'],x['exact_survivors'],x['native_survivors']) for x in proofs])
if __name__=='__main__':main()
