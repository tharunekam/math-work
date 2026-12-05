# Exact integer/Fraction replay of the odd product-fiber moment improvement.
# Mathematical prerequisite: ../../pair-orbit/ODD-FIBER-MOMENTS.md (in run tree).
# Results at B=1000000: core 2300 old 51354, new 51406, 12955 groups;
# core 3000 old 49584, new 49636, 12936 groups. Both gain 52.
# These are support eliminations, NOT contiguous prime-cover or pointwise exclusions.
from math import isqrt
from fractions import Fraction as Q
from collections import defaultdict
import heapq,json,sys

def sieve(n):
    spf=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]==p:
            for j in range(p*p,n+1,p):
                if spf[j]==j:spf[j]=p
    return spf

def factors(n,spf):
    out={}
    while n>1:
        q=spf[n];out[q]=out.get(q,0)+1;n//=q
    return out

def fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%p;d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a,b

def periods(B):
    spf=sieve(2*(B+1)); D={}
    for p in range(3,B+1,2):
        if spf[p]!=p:continue
        T=20 if p==5 else p-1 if p%5 in (1,4) else 2*(p+1)
        assert fib(T,p)==(0,1)
        for q in factors(T,spf):
            while T%q==0 and fib(T//q,p)==(0,1):T//=q
        D[p]=factors(T,spf)
        assert fib(T,p)==(0,1) and all(fib(T//q,p)!=(0,1) for q in D[p])
    return D

def weight(q,d,new):
    return Q(2*d-2,d*d) if new and q%2 else Q(2,d)

def solve(D,C,new):
    base={2:1,3:1}
    for p,fs in D.items():
        if p<=C:
            for q,e in fs.items():base[q]=max(base.get(q,0),e)
    active={p for p in D if p>C}; groups=defaultdict(set); membership=defaultdict(list); weights=defaultdict(Q)
    for p in sorted(active):
        for q,e in D[p].items():
            for j in range(base.get(q,0)+1,e+1):
                key=(q,j);groups[key].add(p);membership[p].append(key);weights[key]+=weight(q,q**(e-j+1),new)
    queue=[(-q,-j) for (q,j),w in weights.items() if w<1];heapq.heapify(queue);rounds=[]
    while queue:
        q,j=map(lambda x:-x,heapq.heappop(queue)); key=q,j;G=groups[key]
        if not G or weights[key]>=1:continue
        ps=sorted(G);rounds.append([q,j,str(weights[key]),ps])
        for p in ps:
            active.remove(p)
            for k in membership[p]:
                qq,jj=k;groups[k].remove(p);old=weights[k];weights[k]-=weight(qq,qq**(D[p][qq]-jj+1),new)
                if weights[k]<1<=old:heapq.heappush(queue,(-qq,-jj))
    return {'core':C,'prime_count':len(D),'base_count':sum(p<=C for p in D),'rounds':rounds,'unremoved':sorted(active),'removed':sum(len(r[3]) for r in rounds),'new':new}

def verify(D,c):
    C=c['core'];base={2:1,3:1};active={p for p in D if p>C};incidence=defaultdict(set)
    for p,fs in D.items():
        if p<=C:
            for q,e in fs.items():base[q]=max(base.get(q,0),e)
    for p in active:
        for q,e in D[p].items():
            for j in range(base.get(q,0)+1,e+1):incidence[q,j].add(p)
    for q,j,w,ps in c['rounds']:
        assert j>base.get(q,0)
        G=incidence[q,j]&active;assert G and sorted(G)==ps
        E=max(D[p][q] for p in G)-j+1
        if c['new'] and q%2:
            den=q**(2*E);num=sum((2*q**(D[p][q]-j+1)-2)*q**(2*(E-D[p][q]+j-1)) for p in G)
        else:
            den=q**E;num=sum(2*q**(E-D[p][q]+j-1) for p in G)
        assert num<den and Q(num,den)==Q(w)
        active.difference_update(G)
    assert sorted(active)==c['unremoved'] and c['removed']==sum(len(r[3]) for r in c['rounds'])
    return True
if __name__=='__main__':
    B=int(sys.argv[1]) if len(sys.argv)>1 else 1000000
    D=periods(B); print('periods',len(D),flush=True)
    for C in (2300,3000):
        old=solve(D,C,False);new=solve(D,C,True)
        for c in (old,new):
            assert verify(D,c);c['bound']=B
            print({k:v for k,v in c.items() if k not in ('rounds','unremoved')},'groups',len(c['rounds']),'survivors',len(c['unremoved']),flush=True)
        assert set(new['unremoved'])<=set(old['unremoved'])
        print('additional',len(set(old['unremoved'])-set(new['unremoved'])),flush=True)
        with open(f'peel-{B}-{C}.json','w') as f:json.dump(new,f,separators=(',',':'))
