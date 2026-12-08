#!/usr/bin/env python3
"""Physical signed forest exchange and triangular-root certificate for R2.H2."""
from collections import Counter, defaultdict
from itertools import combinations
import json, math

def need(p):
    if not p: raise AssertionError('certificate failed')

def boundary(faces):
    d=defaultdict(dict)
    for j,t in enumerate(faces):
        for k in range(len(t)): d[t[:k]+t[k+1:]][j]=(-1)**k
    r=sorted(d); return r,[d[t] for t in r]

def det(a):
    a=[r[:] for r in a];sg=1;prev=1;n=len(a)
    for k in range(n-1):
        if a[k][k]==0:
            z=next((z for z in range(k+1,n) if a[z][k]),None)
            if z is None:return 0
            a[z],a[k]=a[k],a[z];sg=-sg
        p=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=p*a[i][j]-a[i][k]*a[k][j];need(v%prev==0);a[i][j]=v//prev
            a[i][k]=0
        prev=p
    return sg*a[-1][-1]

def forest(n,pairs,order):
    p=list(range(n));out=[]
    def root(x):
        while p[x]!=x:x=p[x]
        return x
    for i in order:
        a,b=pairs[i];u,v=root(a),root(b)
        if u!=v:p[u]=v;out.append(i)
    return out

def gauge(n,rows,T):
    adj=[[] for _ in range(n)]
    for i in T:
        a,b=rows[i];s=-rows[i][a]*rows[i][b]
        adj[a].append((b,s));adj[b].append((a,s))
    S={};C={};q=0
    for a in range(n):
        if a in S:continue
        S[a]=1;C[a]=q;todo=[a]
        for u in todo:
            for v,z in adj[u]:
                if v not in S:S[v]=z*S[u];C[v]=q;todo.append(v)
                else:need(S[v]==z*S[u])
        q+=1
    need(len(T)==n-q)
    Q=[]
    for r in rows:
        v=[0]*q
        for j,z in r.items():v[C[j]]+=S[j]*z
        Q.append(v)
    return Q,q

def rank2(vs):
    b={}
    for v in vs:
        x=sum((z%2)<<i for i,z in enumerate(v))
        while x:
            k=x.bit_length()-1
            if k in b:x^=b[k]
            else:b[k]=x;break
    return len(b)

def goodrank(Q):
    return rank2(q for q in Q if 1<=sum(z!=0 for z in q)<=2 and max(map(abs,q))==1)

def minor(rows,indices,n):return det([[rows[i].get(j,0) for j in range(n)] for i in indices])

L,W=9,3

def point(x,y):
    if x==L:x,y=0,W-y
    if y in (0,W):return ('o',0,0) if x%3==0 else ('b' if y==0 else 't',x%3,0)
    return ('i',x,y)
raw=[]
for x in range(L):
    for y in range(W):
        a,b,c,d=[point(*p) for p in [(x,y),(x+1,y),(x+1,y+1),(x,y+1)]]
        raw.extend([(a,b,c),(a,c,d)])
vs=sorted(set(v for t in raw for v in t));idx={v:i for i,v in enumerate(vs)}
orient=[tuple(idx[v] for v in t) for t in raw]
F=[tuple(sorted(t)) for t in orient];need(len(set(F))==54 and all(len(set(t))==3 for t in F))
E,R=boundary(F);reg=[i for i,r in enumerate(R) if len(r)==2]
need(all(len(r) in (2,3) for r in R))
s=[(-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3)) for t in orient]
q0=[sum(s[j]*a for j,a in r.items()) for r in R]
need(set(map(abs,q0))=={0,2,3})
T0=forest(len(F),{i:tuple(R[i]) for i in reg},[i for i in reg if q0[i]==0])
need(len(T0)==53)
Q,c=gauge(len(F),R,T0);need(c==1 and all(abs(q[0])!=1 for q in Q))
adj=[set() for _ in F]
for i in reg:
    a,b=R[i];adj[a].add(b);adj[b].add(a)
for skip in range(len(F)):
    a=next(i for i in range(len(F)) if i!=skip);seen={a};todo=[a]
    for u in todo:
        for v in adj[u]-seen-{skip}:seen.add(v);todo.append(v)
    need(len(seen)==len(F)-1)
T1=[i for i in T0 if i!=2]+[15]
Q1,c=gauge(len(F),R,T1);need(c==1 and abs(Q1[7][0])==1)
need(abs(minor(R,T1+[7],54))==1)

# Cone off two simple cycles in the complementary graph. Certify the resulting
# integral acyclic 2-complex directly by its physical graph cycle coordinates.
cycles=[[21,20,22],[0,1,20,21,9,6]];K=F[:]
for a,cy in enumerate(cycles,23):
    need(all(tuple(sorted((u,v))) in E for u,v in zip(cy,cy[1:]+cy[:1])))
    K.extend(tuple(sorted((a,u,v))) for u,v in zip(cy,cy[1:]+cy[:1]))
EK,RK=boundary(K);need(len(set(K))==len(K) and all(len(r)>=2 for r in RK))
tree=forest(25,EK,range(len(EK)));need(len(tree)==24)
cycle_rows=[i for i in range(len(EK)) if i not in tree];need(len(cycle_rows)==len(K))
base_det=minor(RK,cycle_rows,len(K));need(abs(base_det)==1)
# Verify d1 d2=0 directly.
for j in range(len(K)):
    z=[0]*25
    for e,r in zip(EK,RK):z[e[0]]-=r.get(j,0);z[e[1]]+=r.get(j,0)
    need(not any(z))
regK=[i for i,r in enumerate(RK) if len(r)==2]
priority=[EK.index(E[i]) for i in T0 if EK.index(E[i]) in regK]+regK
TK=forest(len(K),{i:tuple(RK[i]) for i in regK},priority)
QK,cK=gauge(len(K),RK,TK);need(cK==3 and goodrank(QK)==2)

# Suspension, then complete its edge skeleton by genuine free edge-triangle
# expansions. The 3-faces are unchanged. Alexander duality now gives a
# dimension n=m-4 integrally acyclic input satisfying the R2.H2 numeric range.
m=27;n=m-4;V=set(range(m));H=[t+(a,) for a in (25,26) for t in K]
EH,RH=boundary(H)
TH=[EH.index(t) for t in K]+[EH.index(EK[i]+(25,)) for i in TK]
QH,cH=gauge(len(H),RH,TH);need(cH==3 and goodrank(QH)==2 and rank2(QH)==3)
# Triangular root pivot: a unit on one remaining coordinate, arbitrary values
# on previous pivots. Select physical rows without adding or combining them.
remaining=set(range(cH));pivots=[];order=[]
while remaining:
    candidates=[(i,k) for i,q in enumerate(QH) for k in sorted(remaining) if abs(q[k])==1 and all(q[l]==0 for l in remaining-{k})]
    need(bool(candidates));i,k=candidates[0];pivots.append(i);order.append(k);remaining.remove(k)
selected=TH+pivots;need(len(set(selected))==len(H))
dual_det=minor(RH,selected,len(H));need(abs(dual_det)==1)
# Construct the actual full relative matrix on all physical (n+1)-faces by
# complementing all 3-subsets; zeros omitted, and signs checked individually.
missing=[tuple(sorted(V-set(t))) for t in H];comp=[]
for e,r in zip(EH,RH):
    c=tuple(sorted(V-set(e)));row={}
    for j in r:
        v=next(iter(set(c)-set(missing[j])));need(set(missing[j])<=set(c));row[j]=(-1)**c.index(v)
        need(row[j]*(-1)**(sum(e)+sum(H[j]))==r[j])
    comp.append(row)
comp_det=minor(comp,selected,len(H));need(abs(comp_det)==1)
# Complete edges in the suspension without altering top faces. Every new
# triangle has exactly one absent edge, giving an integral elementary expansion.
E2=set(e for t in H for e in combinations(t,2));F2=set(EH);exp=[]
while len(E2)<math.comb(m,2):
    old=len(E2)
    for u,v in combinations(range(m),2):
        if (u,v) in E2:continue
        w=next((w for w in range(m) if w not in (u,v) and tuple(sorted((u,w))) in E2 and tuple(sorted((v,w))) in E2),None)
        if w is not None:
            t=tuple(sorted((u,v,w)));need(t not in F2);E2.add((u,v));F2.add(t);exp.append([(u,v),t]);break
    need(len(E2)==old+1)
old_top=math.comb(m,3)-len(F2);need(old_top>0 and old_top+len(H)==math.comb(m-1,n))
need(n>=3 and n+4<=m and len(H)>=3*(m-n))
print(json.dumps({'strip':{'vertices':23,'triangles':54,'regular_edges':len(reg),'triple_edges':len(E)-len(reg),'initial_gauge_counts':dict(sorted(Counter(q0).items())),'single_exchange':[2,15,7],'physical_minor_determinant':minor(R,T1+[7],54)},'acyclic_base':{'vertices':25,'edges':len(EK),'triangles':len(K),'cycle_minor_determinant':base_det,'cone_cycles':cycles},'registered_input':{'m':m,'n':n,'missing_n_faces':len(H),'required_threshold':3*(m-n),'dual_edge_expansions':len(exp),'old_top_faces':old_top,'completed_top_faces':old_top+len(H),'forest_pivots':len(TH),'component_count':cH,'initial_good_binary_rank':goodrank(QH),'full_binary_rank':rank2(QH),'triangular_root_rows':[QH[i] for i in pivots],'root_order':order,'dual_minor_determinant':dual_det,'actual_relative_minor_determinant':comp_det,'all_dual_top_faces':H,'edge_expansions':exp,'selected_dual_ridges':[EH[i] for i in selected]},'scope':'Mathematical criterion and exact example; no Lean acceptance or full registered theorem.'},indent=2,sort_keys=True))
