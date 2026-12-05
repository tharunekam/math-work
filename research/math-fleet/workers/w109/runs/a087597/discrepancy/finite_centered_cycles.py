"""Exact smooth congruence tests on single-cycle accepted centered-line words."""
import json,sys
from fractions import Fraction as F
from math import gcd,lcm,isqrt
from collections import Counter
from sympy.utilities.iterables import strongly_connected_components
from centered_lines import graph
from loop_sieve import simple_cycles,primes_upto


def get_templates(r):
    starts,E,final=graph(r.numerator,r.denominator)
    components=strongly_connected_components((list(E),[(s,t) for s in E for t in E[s]]))
    gid={s:i for i,g in enumerate(components) for s in g}
    for s,targets in E.items():
        if sum(gid[t]==gid[s] for t in targets)>1:return None
    cyclic=simple_cycles(E)
    values=set()
    def walk(s,word,first):
        if s not in cyclic:
            if s in final:
                if first is None:values.add(('fixed',int(word)))
                else:values.add(('moving',*first,word))
            for t in E[s]:walk(t,word+str(t[0]),first)
            return
        assert first is None
        states=[s];t=cyclic[s]
        while t!=s:states.append(t);t=cyclic[t]
        V=''.join(str(t[0]) for t in states[1:]+[s])
        for i,t in enumerate(states):
            post=''.join(str(z[0]) for z in states[1:i+1])
            if t in final:values.add(('moving',word,V,post))
            for z in E[t]:
                if z!=cyclic[t]:
                    walk(z,post+str(z[0]),(word,V))
    for s in starts:walk(s,str(s[0]),None)
    return values


def tri(m,u,v):
    z=8*m+1
    if z%(v*v):return None
    w=isqrt(z//(v*v))
    if w*w*v*v!=z:return None
    n=(v*w-1)//2;j=(u*w-1)//2
    ds=list(map(int,str(m)))
    out=int('0'+''.join(str(abs(a-b)) for a,b in zip(ds,ds[1:])))
    assert n*(n+1)//2==m and j*(j+1)//2==out
    return n,j,m


def analyze(p,v,w,u,den,period=2520):
    q=10**len(v);S=10**len(w); tail=int(w or '0');repeat=F(int(v),q-1)
    A=(int(p)+repeat)*S;B=F(tail)-S*repeat
    L=lcm(A.denominator,B.denominator)
    c=int(8*A*L*L);d=int((8*B+1)*L*L)
    assert d
    # For sufficiently large k the p-adic square class equals d for p=2,5.
    for prime,precision in [(2,3),(5,1)]:
        Z=d;val=0
        while Z%prime==0:Z//=prime;val+=1
        bad=val%2 or (Z%8!=1 if prime==2 else Z%5 not in (1,4))
        if bad:
            mcut=val+precision
            k=0;vv=c
            while vv%(prime**mcut)!=0:vv*=q;k+=1
            found=[]
            for i in range(k):
                x=A*q**i+B
                assert x.denominator==1
                t=tri(x.numerator,u,den)
                if t:found.append(t)
            return found,None
    # Reject complete residue classes modulo the joint exponent period.
    alive=set(range(period))
    for prime in primes_upto(1000):
        a=q%prime
        if pow(a,period,prime)!=1:continue
        C,D=c,d;odd=False
        while C%prime==D%prime==0:C//=prime;D//=prime;odd=not odd
        f=1;good=[]
        while True:
            z=(C*f+D)%prime;good.append(z==0 or (not odd and pow(z,(prime-1)//2,prime)==1))
            f=f*a%prime
            if f==1:break
        if not all(good):alive={k for k in alive if good[k%len(good)]}
        if not alive:return [],None
    return [],(c,d,q,len(alive))


if __name__=='__main__':
    old=json.load(open(sys.argv[1])); C=Counter();pending=[];sol=[];entire=[]
    for x,row in old.items():
        if row['extinct']:continue
        r=F(x);terms=get_templates(r)
        if terms is None:C['branching']+=1;continue
        remain=0;f=[]
        for t in terms:
            if t[0]=='fixed':
                C['fixed']+=1;v=tri(t[1],r.numerator,r.denominator);f.extend([v] if v else [])
            else:
                C['moving']+=1
                a,b=analyze(*t[1:],r.numerator,r.denominator)
                f.extend(a)
                if b:
                    remain+=1;pending.append((x,t,b))
        if not remain:entire.append(x);sol.extend((x,*z) for z in set(f))
    C['unresolved moving']=len(pending)
    print(C,'entire lines',entire,'complete solutions',sol)
    for line,t,b in pending:print('unresolved',line,t,b)
