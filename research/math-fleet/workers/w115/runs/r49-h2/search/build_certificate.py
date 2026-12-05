"""Build a fixed-window search DAG and witness table for the Fermat prime 65537.

The increasing-prefix search is adapted from Hargrave, Zenodo 24713536.
Run with Python 3 and SymPy. Only omitted candidates need a proper divisor.
"""
import json
import sys
from collections import Counter
from pathlib import Path
from horizon_search import subset_products, is_prime
from sympy import factorint

Z=65537
def build(alo,ahi,elo,check_budget=True):
    u,v=2**alo,Z**elo
    ln,ld=2*u*v,(u+1)*(v+1)
    un,ud=(2*2**ahi,2**ahi+1) if ahi else (2,1)
    tree=[]; factors={}; cols=Counter()
    def visit(low,roots,num,den,budget):
        key=len(tree);tree.append(None)
        if (check_budget and ahi and budget>ahi) or num*ud>=un*den:
            tree[key]=[0,[]];return key
        diff=ln*den-ld*num
        if diff<=0:raise ArithmeticError('prefix in target interval')
        layers=2
        while True:
            loss=2*len(roots)+4*layers+4
            cutoff=max(low,ln*den*loss//diff+1)
            if 2*cutoff<=Z**layers:break
            layers+=1
        children=[]; forms=[]
        for d,D in subset_products(roots,(cutoff+1)//2):
            base=d*2
            while base<=cutoff+1:
                b=max(1,(low//(base//2)+1).bit_length()-1)
                term=base<<(b-1)
                while term<=cutoff+1:
                    p=term-1
                    if p>low and p!=Z:forms.append((p,D,b))
                    b+=1;term*=2
                base*=Z
        for p,D,b in sorted(forms):
            if is_prime(p):
                rs=tuple(q for q in roots if q not in D)+(p,)
                children.append([p,visit(p,rs,num*(p+1),den*p,budget+b)])
            elif p not in factors:
                f=next((t for t in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97) if p%t==0),0)
                if not f:
                    f=min(factorint(p))
                f=int(f)
                assert 1<f<p and p%f==0
                factors[p]=f
        tree[key]=[cutoff,children]
        cols[layers]+=1
        return key
    visit(2,(),1,1,0)
    return {'a_min':alo,'a_max':ahi,'e_min':elo,'z':Z,'check_budget':check_budget,'layers':dict(cols),'tree':tree,'factors':sorted(factors.items())}
if __name__=='__main__':
    cases=[(16,16,16,True),(16,16,16,False),(80,0,16,False)]
    for a,A,e,check_budget in cases:
        data=build(a,A,e,check_budget)
        suffix='_no_budget' if a==16 and not check_budget else ''
        name=Path(__file__).with_name(f'certificate_a{a}{suffix}.json')
        name.write_text(json.dumps(data,separators=(',',':'))+'\n')
        print(a,len(data['tree']),data['layers'],len(data['factors']),sum(f>97 for _,f in data['factors']),max(x for x,_ in data['tree']),name.stat().st_size,flush=True)
