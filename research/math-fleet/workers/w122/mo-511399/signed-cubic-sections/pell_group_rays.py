"""Detect a common denominator obstruction for *all* multiples of a generically given point."""
import sys,json
from itertools import product
from math import gcd
from fractions import Fraction
from conic_sections import root,Rat
from pell_group_sections import add,group,torsion,A,integral_tail,params
from check_conic import hom

def check(word):
    i,j,k,t=word;p=add(group(i,j,k),torsion[t]);assert p is not None
    # After transformation to the short integral Weierstrass equation X=9bc*x+3B,
    # X is integral exactly when 9bc*x is integral; 3B is always integral.
    coord=9*A*p[0];tail=integral_tail(coord)
    if tail is None:return dict(method='regular short coordinate')
    h,end,B=tail;n=max(coord.n.degree(),coord.d.degree());exceptional=[];checked=0
    for u,v,delta,t0,s in params(B.bit_length()):
        if v>B:continue
        checked+=1
        a=hom(coord.n,u,v,n);b=hom(coord.d,u,v,n)
        if b and a%b==0:exceptional.append(t0)
    return dict(method='finite integral short coordinates',principal_order=h,cutoff=B,finite=checked,exceptional=exceptional)
def run(R):
    path=root/'pell-multiple-rays.jsonl'
    previous={tuple(row['word']) for row in map(json.loads,path.read_text().splitlines())} if path.exists() else set()
    with path.open('a') as f:
        for radius in range(1,R+1):
            for i,j,k in product(range(-radius,radius+1),repeat=3):
                if sum(map(abs,(i,j,k)))!=radius or gcd(i,j,k)!=1 or next(a for a in (i,j,k) if a)<0:continue
                for t in range(4):
                    word=i,j,k,t
                    if word in previous:continue
                    result=check(word);f.write(json.dumps(dict(word=word,**result),separators=(',',':'))+'\n');f.flush()
            print(radius,flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 5)
