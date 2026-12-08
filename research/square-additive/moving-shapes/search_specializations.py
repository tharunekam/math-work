"""Try new sections on dual elliptic curves from small positive rational triples."""
import argparse
import importlib.util
import json
from fractions import Fraction
from itertools import combinations,product
from math import gcd,isqrt,prod
from pathlib import Path

spec=importlib.util.spec_from_file_location('moving_shapes',Path(__file__).with_name('moving_shapes.py'))
lib=importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)


def prime_data():
    result=[]
    for p in range(601,1500):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        result.append((p,[0]+[pow(i,-1,p) for i in range(1,p)],{i*i%p for i in range(p)}))
    return result


def modular_add(C,p,inv):
    a=sum(C)%p
    b=sum(i*j for i,j in combinations(C,2))%p
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;u,v=Q
        if x==u:
            if (y+v)%p==0:return None
            slope=(3*x*x+2*a*x+b)*inv[2*y%p]%p
        else:slope=(v-y)*inv[(u-x)%p]%p
        z=(slope*slope-a-x-u)%p
        return z,(slope*(x-z)-y)%p
    return add


def multiples(add,P,h,p=None):
    pos=[None]
    for _ in range(h):pos.append(add(pos[-1],P))
    def negate(Q):
        if Q is not None:return (Q[0],-Q[1] if p is None else -Q[1]%p)
    return [negate(Q) for Q in pos[:0:-1]]+pos


def reduced(x,p,inv):
    if not x.denominator%p:raise ZeroDivisionError
    return x.numerator*inv[x.denominator%p]%p


def anchor_search(A,B,R,I,primes,h,vectors):
    C=[B[i] for i in I]
    E=[j for j in range(len(B)) if j not in I]
    points=[(a,prod(row[i] for i in I)) for a,row in zip(A,R,strict=True)]
    mask_all=(1<<len(E))-1
    active=[(v,mask_all) for v in vectors]
    used=0
    for p,inv,squares in primes:
        try:
            bb=[reduced(b,p,inv) for b in B]
            cc=[bb[i] for i in I]
            pp=[(reduced(x,p,inv),reduced(y,p,inv)) for x,y in points]
        except ZeroDivisionError:continue
        if len(set(cc))!=3:continue
        add=modular_add(cc,p,inv)
        table=[multiples(add,P,h,p) for P in pp]
        left=[[add(u,v) for v in table[1]] for u in table[0]]
        valid_masks={}
        def mask(x):
            if x not in valid_masks:
                valid_masks[x]=sum((1<<e) for e,j in enumerate(E) if (x+bb[j])%p in squares)
            return valid_masks[x]
        keep=[]
        for v,old in active:
            P=add(left[h+v[0]][h+v[1]],table[2][h+v[2]])
            new=old if P is None else old&mask(P[0])
            if new:keep.append((v,new))
        used+=1;active=keep
        if used==24 or not active:break
    assert used==24 or not active
    add=lambda P,Q:lib.point_add(C,P,Q)
    table=None;hits={};known=inf=rejected=0
    for v,accepted in active:
        if table is None:table=[multiples(add,P,h) for P in points]
        P=add(add(table[0][v[0]+h],table[1][v[1]+h]),table[2][v[2]+h])
        if P is None:inf+=1;continue
        x,y=P
        assert y*y==prod(x+b for b in C)
        if x in A:known+=1;continue
        assert all(lib.is_square(x+B[i]) for i in I)
        extra=[j for e,j in enumerate(E) if accepted&(1<<e) and lib.is_square(x+B[j])]
        if not extra:rejected+=1;continue
        hits.setdefault(str(x),{'coefficients':v,'anchor_multiples':[i+1 for i in I],
                             'all_passing_multiples':sorted(i+1 for i in [*I,*extra])})
    return list(hits.items()),(len(active),known,inf,rejected)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--height',type=int,default=15)
    ap.add_argument('--coefficient',type=int,default=2)
    ap.add_argument('--columns',type=int,default=7)
    ap.add_argument('--anchor-prefix',type=int,default=5)
    args=ap.parse_args();h=args.coefficient
    vectors=[v for v in product(range(-h,h+1),repeat=3)
             if v>(0,0,0) and sum(map(abs,v))>1]
    primes=prime_data()
    summary={'parameters':vars(args),'primitive_seeds':0,'degenerate_seeds':[],
             'anchor_presentations':0,'vectors_mod_sign_after_omitting_unit_vectors':0,
             'modular_survivors':0,'known_rows':0,'infinities':0,'extra_square_rejections':0,
             'four_or_more_matches':[],'five_by_five':[]}
    for r,s,t in combinations(range(1,args.height+1),3):
        if gcd(r,s,t)>1:continue
        summary['primitive_seeds']+=1
        if s*t==r*(s+t) or (s*t)**2==r*r*(s*s+t*t):
            summary['degenerate_seeds'].append([r,s,t])
            continue
        A,B,R=lib.family(Fraction(t,r),args.columns,s=Fraction(s,r))
        assert len(set(B))==len(B)
        byrow={}
        for I in combinations(range(args.anchor_prefix),3):
            entries,counts=anchor_search(A,B,R,I,primes,h,vectors)
            summary['anchor_presentations']+=1
            summary['vectors_mod_sign_after_omitting_unit_vectors']+=len(vectors)
            for k,z in zip(['modular_survivors','known_rows','infinities','extra_square_rejections'],counts):
                summary[k]+=z
            for label,entry in entries:
                byrow.setdefault(label,entry)
        for label,entry in byrow.items():
            summary['four_or_more_matches'].append({'seed':[r,s,t],'row':label,**entry})
        for (x,f),(y,g) in combinations(byrow.items(),2):
            common=sorted(set(f['all_passing_multiples'])&set(g['all_passing_multiples']))
            if len(common)>=5:
                summary['five_by_five'].append({'seed':[r,s,t],'extra_rows':[x,y],'column_multiples':common})
    print(json.dumps(summary,indent=2))

if __name__=='__main__':
    main()
