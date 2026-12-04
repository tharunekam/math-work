"""Independent interval check of the eight surviving (4,9) resultant lifts."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys
import sympy as sp
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'matching_rigidity'))
from thirteen_multi_algebra import angular_coordinates,rows,graph,model,test,x,y
from thirteen_two_eleven import hall,substitute

D=10**21
def ceil(a,b):return -((-a)//b)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(a,k):return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)
def mul(a,b):
    vals=[v*w for v in a for w in b]
    return min(vals)//D,ceil(max(vals),D)
def unit(t):
    # cos(2 atan(t)) decreases, sin(2 atan(t)) increases on 0<=t<1.
    l,h=t
    return ((D*(D*D-h*h)//(D*D+h*h),ceil(D*(D*D-l*l),D*D+l*l)),
            (2*l*D*D//(D*D+l*l),ceil(2*h*D*D,D*D+h*h)))
def cmul(a,b):
    return add(mul(a[0],b[0]),scale(mul(a[1],b[1]),-1)),add(mul(a[0],b[1]),mul(a[1],b[0]))

def reduced_coeffs(f,p):
    # Work modulo p(x) first, removing excluded y-factors in that quotient.
    q=sp.rem(f,p.as_expr(),x)
    assert q!=0
    for edge in (3*y*y-1,y,y+x,y-x):
        while sp.degree(q,y)>0:
            quot,rem=sp.div(q,edge,y)
            if sp.rem(rem,p.as_expr(),x)!=0:break
            q=sp.rem(quot,p.as_expr(),x)
            assert q!=0
    poly=sp.Poly(q,x,y,domain=sp.QQ).clear_denoms(convert=True)[1]
    return [[int(poly.coeff_monomial(x**i*y**j))
             for j in range(poly.degree(y)+1)]
            for i in range(poly.degree(x)+1)]

def evaluate_horner(coeffs,X,Y):
    outer=(0,0)
    for row in reversed(coeffs):
        inner=(0,0)
        for c in reversed(row):inner=add(mul(inner,Y),(D*c,D*c))
        outer=add(mul(outer,X),inner)
    return outer

def boxes(f,p,L,R,raw,ranks):
    X=(int(sp.floor(D*L)),int(sp.ceiling(D*R)))
    q=reduced_coeffs(f,p)
    total=0;stack=[(0,ceil(7*D,12),0)]
    while stack:
        l,h,depth=stack.pop()
        total+=1
        if h<=X[0]:continue
        lo,hi=evaluate_horner(q,X,(l,h))
        if lo>0 or hi<0:continue
        units=(unit(X),unit((l,h)))
        @lru_cache(None)
        def power(i,n):
            if n==0:return ((D,D),(0,0))
            if n<0:
                a,b=power(i,-n);return a,scale(b,-1)
            return cmul(units[i],power(i,n-1))
        @lru_cache(None)
        def cosine(i,j):return cmul(power(0,i),power(1,j))[0]
        intervals={}
        for t,poly in raw.items():
            s=(0,0)
            for e,c in poly.items():s=add(s,scale(cosine(*e),c))
            intervals[t]=s
        if any(hi<=0 or lo>D for lo,hi in intervals.values()):continue
        count=0;prev_hi=None
        for lo,hi in sorted(intervals.values(),key=lambda v:v[1]):
            if prev_hi is None or lo>prev_hi:count+=1;prev_hi=hi
        if count>=9:continue
        fixed={}
        for t,b in intervals.items():
            a,c=ranks[t]
            if a==c:
                old=fixed.get(a,(0,D))
                fixed[a]=(max(old[0],b[0]),min(old[1],b[1]))
        if any(lo>hi for lo,hi in fixed.values()):continue
        if any(all(k in fixed and (fixed[k][0]>b[1] or fixed[k][1]<b[0])
                   for k in range(ranks[t][0],ranks[t][1]+1)) for t,b in intervals.items()):continue
        assert depth<48,(X,(l,h),q)
        mid=(l+h)//2
        stack.extend(((l,mid,depth+1),(mid,h,depth+1)))
    return total

def run():
    wanted={'1022202011110','2022201011110','0102320201221','0202320101221'}
    total=Counter()
    for J,K,word,ranks,_ in rows('thirteen_four_nine_ranks.txt'):
        if ''.join(map(str,word)) not in wanted:continue
        raw=angular_coordinates(J,K,word)
        if len(set(word))==4:
            pairs={tuple(sorted(word[j] for j in arc)) for t,arc in graph(J,K)[3]
                   if len(arc)==2 and ranks[t]==(3,3)}
            assert len(pairs)==1
            raw=substitute(raw,next(iter(pairs)))
        eqs=model(ranks,raw)
        residual=test(eqs+hall(ranks,raw))
        if not residual:continue
        total['word cases']+=1
        for f,G in residual:
            assert G.gens==(x,) and not G.is_zero
            for p,_ in G.factor_list()[1]:
                for (l,h),_ in p.intervals(eps=sp.Rational(1,2**72)):
                    if h<=0 or l>=sp.Rational(1,5):continue
                    total['isolated real fibers']+=1
                    total['exact boxes']+=boxes(f,p,l,h,raw,ranks)
    assert total['word cases']==8 and total['isolated real fibers']==20
    print(dict(total))
if __name__=='__main__':run()
