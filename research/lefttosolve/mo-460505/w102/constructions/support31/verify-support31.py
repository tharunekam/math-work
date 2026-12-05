"""Standard library verifier for all support-30 exclusions.
Run next to the two certificates JSON files.
No optimizer, no floating point. All matrix columns are regenerated independently.
"""
import json
from pathlib import Path
from itertools import product
from math import comb,prod
from collections import Counter
P=Path(__file__).resolve().parent
# The support-29 certificate also works without any upper hyperplane bound.
coeff={(0,0):-2160,(0,1):513,(1,0):620,(0,2):-36,(1,1):-123,(2,0):-120,(1,2):6,(2,1):15,(3,0):12}
# Enumerate all nondecreasing positive partitions for the support-30 census.
def parts(n,s,low=1,budget=54):
    if n==0:
        if s==0:yield ()
        return
    for w in range(low,min(12,s//n)+1):
        cost=max(0,26-9*w)+max(0,6*w-27)
        if cost<=budget and s-w<=12*(n-1):
            for a in parts(n-1,s-w,w,budget-cost):yield (w,)+a
H={tuple(Counter(a)[k] for k in range(1,13)) for a in parts(30,108)}
assert len(H)==588
seen=set()


def C(n,k):return comb(n,k) if 0<=k<=n else 0

for a in range(0,22,3):
    for b in range(9):
        if 4*a+3*b>=24:
            assert sum(v*C(a,i)*C(b,j) for (i,j),v in coeff.items())>=0
assert sum(v*C(21,i)*C(8,j)*(3**(7-i-j)-1)//2 for (i,j),v in coeff.items())==-11736
print('support 29 exact moment certificate: -11736')

def analytic(h):
    weights=[i for i in range(1,13) for _ in range(h[i-1])]
    L=[w for w in weights if w<=2];G=[w for w in weights if w>=5]
    lo=sum(26-9*w for w in L);hi=sum(6*w-27 for w in G)
    return max((lo+1)//2,lo-C(len(L),2))+max((hi+1)//2,hi-C(len(G),2))
retired={h for h in H-seen if analytic(h)>27};assert len(retired)==461
seen|=retired

def tuples(sizes,total=None):
    for t in product(*(range(s+1) for s in sizes)):
        if total is None or sum(t)==total:yield t

def pairs(n):return [(i,j) for i in range(n) for j in range(i,n)]

def paircounts(t):return [C(t[i],2) if i==j else t[i]*t[j] for i,j in pairs(len(t))]

def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))

def pick(t,a):return prod(C(s,k) for s,k in zip(t,a))

def classinfo(h):
    ws=[0]+[w for w in range(1,13) if h[w-1]]
    sz=[82]+[h[w-1] for w in ws[1:]]
    return ws,sz

nh=0
for r in json.loads((P/'support30-host-first-certificates.json').read_text())['certificates']:
    h=tuple(r['hist']);assert h in H-seen;seen.add(h)
    w,s=classinfo(h);k=len(s);v=r['coeff'];assert all(isinstance(a,int) for a in v) and len(v)==k+C(k+1,2) and min(v[k:])>=0
    rhs=[a*(1+3*b) for a,b in zip(s,w)]+paircounts(s)
    assert dot(v,rhs)==r['sum']<0
    for c in tuples([min(4,a) for a in s],4):
        assert dot(v,list(c)+paircounts(c))>=0
        nh+=1
assert len(H-seen)==5
print('analytic exclusions',len(retired),'host LP exact exclusions',122,'host columns',nh,'last patterns',sorted(H-seen))

# Rebuild the joint fourth-moment system columnwise. The row order of
# fourth-degree compositions follows lex order of the expanded index list.
J=json.loads((P/'support30-joint-108-certificates.json').read_text())
for r in J:
    h=tuple(r['hist']);assert h in H-seen;seen.add(h)
    w,s=classinfo(h);W=w[1:];S=s[1:];n=len(S)
    terms=[t for t in tuples([3]*n) if sum(t)<=3]
    fourth=sorted(tuples([4]*n,4),key=lambda t:tuple(i for i,c in enumerate(t) for _ in range(c)))
    fourth=[t for t in fourth if pick(S,t)>0]
    # List type-by-type bounds L; negative beta is absent.
    L=[]
    for t in fourth:
        row=[]
        for i,j in pairs(n):
            beta=tuple(a-(k==i)-(k==j) for k,a in enumerate(t))
            if min(beta)<0:row.append(0);continue
            rem=tuple(a-(k==i)-(k==j) for k,a in enumerate(S))
            row.append(min(a//b for a,b in zip(rem,beta) if b>0))
        L.append(row)
    rhs=[pick(S,t)*(3**(7-sum(t))-1)//2 for t in terms]+[a*(1+3*b) for a,b in zip(s,w)]+paircounts(s)
    eq=len(terms)+len(s)
    for t,l in zip(fourth,L):
        rhs.extend([-13*pick(S,t),39*pick(S,t)+27*dot(l,paircounts(S))])
    rhs.append(39*C(30,4)+27*14*C(30,2))
    v=r['coeff'];assert all(isinstance(a,int) for a in v) and len(v)==len(rhs) and eq==r['equalities'] and len(v)-eq==r['inequalities'] and min(v[eq:])>=0
    assert dot(v,rhs)==r['sum']<0
    nx=ny=0
    for x in tuples(S):
        weight=dot(W,x)
        if not 24<=weight<=108 or weight%3:continue
        col=[pick(x,t) for t in terms]+[0]*(len(s)+C(len(s)+1,2))
        for t in fourth:col.extend([-pick(x,t),3*pick(x,t)])
        col.append(3*C(sum(x),4));assert dot(v,col)>=0
        nx+=1
    for c in tuples([min(4,a) for a in s],4):
        col=[0]*len(terms)+list(c)+paircounts(c)
        for t,l in zip(fourth,L):
            ishost=int(c==(0,)+t)
            col.extend([27*ishost,27*(dot(l,paircounts(c[1:]))-3*ishost)])
        col.append(27*(14*C(4-c[0],2)-3*(c[0]==0)));assert dot(v,col)>=0
        ny+=1
    assert [nx,ny]==r['columns']
    print('joint exact certificate',list(h),'columns',nx,ny,'negative',r['sum'])
assert H==seen
print('ALL',len(H),'support-30 weight histograms excluded; zero unclassified')
