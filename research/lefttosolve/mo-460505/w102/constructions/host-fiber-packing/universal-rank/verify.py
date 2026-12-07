#!/usr/bin/env python3
"""Exact finite checks supporting the universal-rank lemmas; stdlib only."""
from itertools import combinations, product, combinations_with_replacement
from collections import Counter
from math import comb

class Ternary:
    def __init__(self,d):
        self.n=3**d;self.d=d
        self.V=[tuple(i//3**j%3 for j in range(d)) for i in range(self.n)]
        self.add=[[self.enc(a+b for a,b in zip(x,y)) for y in self.V] for x in self.V]
        self.neg=[self.enc(-a for a in x) for x in self.V]
        self.pr=[min(x,self.neg[x]) for x in range(self.n)]
        self.A=[3**i for i in range(d)]+[self.n-1] # sum zero
        self.Ap=set(self.pr[x] for x in self.A)
        self.pairs=list(combinations(range(d+1),2))
        self.ds={ij:{self.add[x][y] for x in (self.A[ij[0]],self.neg[self.A[ij[0]]]) for y in (self.A[ij[1]],self.neg[self.A[ij[1]]])} for ij in self.pairs}
    def enc(self,x):return sum(a%3*3**j for j,a in enumerate(x))
    def span(self,vs):
        s={0}
        for v in vs:s={self.add[x][y] for x in s for y in (0,v,self.neg[v])}
        return {self.pr[x] for x in s if x}
    def ends(self,x,y):return {self.pr[self.add[x][y]],self.pr[self.add[x][self.neg[y]]]}
    def cell(self,r,ij):
        a,b=[self.A[i] for i in ij]
        return {self.add[self.add[r][x]][y] for x in (0,a,self.neg[a]) for y in (0,b,self.neg[b])}
    def triple_census(self):
        F=set.union(*(self.span([self.A[i] for i in ij]) for ij in self.pairs))
        H=[self.span([self.A[i] for i in ijk]) for ijk in combinations(range(len(self.A)),3)]
        return {s:sum(s in h for h in H) for s in range(1,self.n) if self.pr[s]==s and s not in F}

g=Ternary(4);C=g.triple_census();assert Counter(C.values())=={2:15}
print('FRAME',sorted(Counter(C.values()).items()))
# All signed paths on three different labels with consecutive labels disjoint.
# No cap assumptions except distinct vertices in the claimed path.
ct=Counter()
for p,q,r in product(g.pairs,repeat=3):
    if len({p,q,r})!=3 or set(p)&set(q) or set(q)&set(r):continue
    for a,b,c in product(g.ds[p],g.ds[q],g.ds[r]):
        s1=a;s2=g.add[a][b];s3=g.add[s2][c];ct['total']+=1
        if len({0,s1,s2,s3})!=4:ct['repeat']+=1;continue
        W=g.cell(s2,r)
        if 0 in W:ct['short']+=1
        elif any(x in W for a in g.A for x in (a,g.neg[a])):ct['secant']+=1
        else:ct['survive']+=1
assert ct['total']==3840 and not ct['survive']
print('PATH3',sorted(ct.items()))

g=Ternary(5);C=g.triple_census();assert Counter(C.values())=={0:15,1:60,2:10}
print('CIRCUIT',sorted(Counter(C.values()).items()))
# Every 3-space through a specified A pair contains another A or a
# nonshort endpoint of a secant between two other A.
F={ij:g.ends(*(g.A[i] for i in ij)) for ij in g.pairs}
ct=Counter()
for ij in g.pairs:
    planes={frozenset(g.span([g.A[i] for i in ij]+[v])) for v in range(1,g.n)}
    for H in planes:
        if len(H)!=13:continue
        ct['total']+=1
        if len(H&g.Ap)>2:ct['thirdA']+=1
        elif any(E&H for kl,E in F.items() if not(set(ij)&set(kl))):ct['foreign_secant']+=1
        else:ct['survive']+=1
assert ct['total']==195 and not ct['survive']
print('PAIRPLANES',sorted(ct.items()))
# Compatible balanced points: no third A on their secant, no collision
# of any of their mandatory A-secants (2A hosts in U impossible).
B=sorted(s for s in C if C[s]==0)
E={s:set.union(*(g.ends(s,a) for a in g.A)) for s in B}
assert all(len(x)==12 for x in E.values())
allowed={p for p in combinations(B,2) if not (E[p[0]]&E[p[1]]) and not(g.ends(*p)&g.Ap)}
print('BALANCED',B,len(allowed));assert len(allowed)==60
rosters={}
for k in range(1,7):
    rosters[k]=[S for S in combinations(B,k) if all(p in allowed for p in combinations(S,2)) and not any(g.ends(*p)&set(S) for p in combinations(S,2))]
assert [len(rosters[k]) for k in range(1,7)]==[15,60,60,30,6,0]
print('ROSTERS',[len(rosters[k]) for k in range(1,7)])
# A residual host contained U after triple hosts are excluded must contain
# either 1 A + 3 balanced or 4 balanced. Neither roster spans a plane.
counts=[sum(len(g.span([a,*S]))==13 for S in rosters[3] for a in g.A),sum(len(g.span(S))==13 for S in rosters[4])]
assert counts==[0,0];print('CONTAINED',len(rosters[3])*6,len(rosters[4]),counts)
# Hyperplane arithmetic when two triple hosts force the old 11-host roster.
# p outside its 6-space; y = # weight-2, t = # weight-3 inside.
rows=[]
for y,t in product(range(8),range(18)):
    W=7+2*y+3*t
    if W%3:continue
    C=W//3
    if C<11:continue
    n=24-y-t;low=6*(12-n//2);high=C+13
    rows.append((y,t,C,n,low,high))
    assert low>high
print('TWO_TRIPLE_HYPERPLANES',len(rows),min(r[-2]-r[-1] for r in rows))
# Partition lower bounds for 7 exterior L over four quotient directions.
minhosts=lambda k:3*k-min(k*k//4,3*k//2)
parts=[p for p in combinations_with_replacement(range(8),4) if sum(p)==7 and sum(map(minhosts,p))<=15]
assert parts==[(0,0,0,7),(0,0,1,6),(0,0,2,5),(0,0,3,4),(0,1,1,5)]
print('PROFILES',parts)
# All 7 L in one hyperplane and p outside: min 11 pair hosts.
for y,t in product(range(8),range(18)):
    W=7+2*y+3*t
    if W%3 or W//3<11:continue
    n=24-y-t
    assert 6*(12-n//2)>W//3+15
print('ONE_GROUP_ANCHOR_OUTSIDE',0)
# (5,1,1) profile: exact K2,3 local signed normal forms.
P=[(0,1),(2,3),(4,5)];Q=[(3,4),(0,5),(1,2)];R=[tuple(sorted(set(range(6))-set(p)-set(q))) for p,q in zip(P,Q)]
rows=[];ct=Counter()
for r in product(*(sorted(g.ds[p]) for p in P)):
    for t in sorted(set.intersection(*({g.add[r[i]][d] for d in g.ds[Q[i]]} for i in range(3)))):
        ct['relations']+=1;S=[0,t,*r]
        if len(set(S))!=5:continue
        if any(g.add[x][g.neg[y]] in set(g.A+[g.neg[a] for a in g.A]) for x,y in combinations(S,2)):continue
        if any(g.add[g.add[x][y]][z]==0 for x,y,z in combinations(S,3)):continue
        H=[({0,r[i]},P[i],g.cell(0,P[i])) for i in range(3)]+[({t,r[i]},Q[i],g.cell(t,Q[i])) for i in range(3)]+[({r[i]},R[i],g.cell(r[i],R[i])) for i in range(3)]
        if any(W&set(S)!=O for O,ij,W in H):continue
        if any(W&Z!=O&B for (O,ij,W),(B,kl,Z) in combinations(H,2) if len(O)==2 or len(B)==2):continue
        if any(g.add[s][a] in W for O,ij,W in H for s in S for i in range(6) if not(s in O and i in ij) for a in (g.A[i],g.neg[g.A[i]])):continue
        rows.append(S)
assert rows==[[0,140,5,45,161],[0,196,7,63,202]] and ct['relations']==2
print('K23',ct['relations'],rows)
