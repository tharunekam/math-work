"""Generate new common-squareclass D(1) extensions by exact addition on the concordant-forms elliptic curve."""
import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
import time
from itertools import combinations
from pathlib import Path
from exotic_d1 import edge,root,h
from transpose_search import rational_square


def plus(P,Q,c2,c1):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,v=Q
    if x==z:
        if y==-v:return None
        m=(3*x*x+2*c2*x+c1)/(2*y)
    else:m=(v-y)/(z-x)
    u=m*m-c2-x-z
    return u,m*(x-u)-y


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--terms',type=int,choices=[2,3],required=True);p.add_argument('--multiple',type=int,default=3)
    p.add_argument('--height-bits',type=int,required=True);p.add_argument('--focus',type=int,nargs='*')
    a=p.parse_args();seeds=json.loads(a.input.read_bytes())['pair_records'];stats=[];start=time.monotonic()
    with Path(str(a.out)+'.in').open('w') as out:
        for rec in seeds:
            i=rec['pair_index'];A,B=map(F,rec['pair'])
            if a.focus and i not in a.focus:continue
            r2=B/A; assert rational_square(r2)
            c2=1+r2;c1=r2
            inp=sorted({A,B,*map(F,rec['extra_common_squareclass_values'])})
            base=[]
            for y in inp:
                X=1/(A*y);Y=root(X)*root(X+1)*root(X+r2)
                assert Y*Y==X*(X+1)*(X+r2)
                base.append((X,Y))
            seen={}
            def accept(P):
                if P is None:return
                X,Y=P
                if X<=0 or h(X)>a.height_bits or X in seen:return
                assert Y*Y==X*(X+1)*(X+r2)
                assert rational_square(X) and rational_square(X+1) and rational_square(X+r2)
                elem=1/(A*X)
                assert edge(A,elem) and edge(B,elem) and rational_square(elem/A)
                seen[X]=elem
            for P in base:
                T=None
                for k in range(1,a.multiple+1):
                    T=plus(T,P,c2,c1);accept(T)
            for ip,P in enumerate(base):
                for iq in range(ip+1,len(base)):
                    Q=base[iq]
                    for sign in [1,-1]:
                        S=plus(P,(Q[0],sign*Q[1]),c2,c1);accept(S)
                        if a.terms==3:
                            for R in base[iq+1:]:
                                for e in [1,-1]:accept(plus(S,(R[0],e*R[1]),c2,c1))
            vals=sorted(set(seen.values())-{A,B})
            for j,v in enumerate(vals):out.write(f'{i} {j} {v}\n')
            stats.append(dict(pair=i,a=str(A),b=str(B),initial=len(inp),extra_vertices=len(vals),
                              genuinely_new=len(set(vals)-set(inp))))
            print('pair',i,'input',len(inp),'extra total',len(vals),flush=True)
    result=dict(terms=a.terms,multiple=a.multiple,height_bits=a.height_bits,pairs=stats,seconds=time.monotonic()-start,
                source_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest())
    Path(str(a.out)+'.index.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
