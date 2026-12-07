from math import gcd,isqrt
from itertools import combinations
from collections import Counter
import json,sys

def directions(W):
    return [(x,y) for x in range(W) for y in range(1-W,W) if x>0 or y>0]
def det(u,v): return u[0]*v[1]-u[1]*v[0]
def mul_forms(u,v): return u[1]*v[1],-u[1]*v[0]-u[0]*v[1],u[0]*v[0]

def qval(f,d):
    a,b,c=f; x,y=d;return a*x*x+b*x*y+c*y*y

def cover(N,blocks): return N>0 and all(any(N%p==0 for p in b) for b in blocks)
def forms(W,blocks):
    D=directions(W); L=len(D); d=[[det(u,v) for v in D] for u in D]; stats=Counter(); out={}
    for i,j,k in combinations(range(L),3):
        A,B,C=d[j][k],d[k][i],d[i][j]
        if not A*B*C:continue
        stats['independent_triples']+=1
        N=abs(A*B*C)
        if not cover(N,blocks):continue
        stats['det_product_cover']+=1
        delta=4*A*A*B*B-(C*C-A*A-B*B)**2
        if delta<=0:continue
        stats['positive']+=1
        if isqrt(delta)**2!=delta:continue
        stats['square_delta']+=1
        u,v,w=D[i],D[j],D[k]
        f=tuple(- (1 if A*B*C>0 else -1)*(C*r+A*s+B*t) for r,s,t in zip(mul_forms(u,v),mul_forms(v,w),mul_forms(w,u)))
        assert 4*f[0]*f[2]-f[1]**2==delta and f[0]>0
        assert qval(f,u)==qval(f,v)==qval(f,w)==N
        g=gcd(*f);f=tuple(t//g for t in f)
        if not cover(N//g,blocks):continue
        stats['normalized_cover']+=1
        out.setdefault(f,(u,v,w,N//g))
    return stats,out

def adjacency(W,f,blocks):
    P=[(x,y) for x in range(W) for y in range(W)]; N=len(P); edge=[0]*N; vals={}
    for i,j in combinations(range(N),2):
        q=qval(f,(P[i][0]-P[j][0],P[i][1]-P[j][1]))
        if cover(q,blocks):edge[i]|=1<<j;edge[j]|=1<<i;vals[i,j]=q
    return P,edge,vals

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b

# Exact search with triple anchor: all pins, all equal-norm triples of neighbors.
# For each triple B0, A subset of common neighbors containing pin; enumerate
# A of size n and then B extensions among its common neighbors.
def anchored(W,f,blocks,n,stop_after=None):
    P,E,V=adjacency(W,f,blocks);N=len(P);stats=Counter(); best=None
    def val(i,j):return V[min(i,j),max(i,j)]
    for a in range(N):
        by={}
        for b in bits(E[a]):by.setdefault(val(a,b),[]).append(b)
        for bs in by.values():
            for B0 in combinations(bs,3):
                stats['anchors']+=1
                I=E[B0[0]]&E[B0[1]]&E[B0[2]]
                if I.bit_count()<n:continue
                stats['extendible_anchors']+=1
                for tail in combinations(list(bits(I & ~(1<<a))),n-1):
                    A=(a,)+tail;J=E[a]
                    for i in tail:J&=E[i]
                    if J.bit_count()<n:continue
                    rest=J
                    for b in B0:rest &= ~(1<<b)
                    for bt in combinations(list(bits(rest)),n-3):
                        B=B0+bt; stats['balanced_anchor_extensions']+=1
                        S=sorted({val(i,j) for i in A for j in B});g=gcd(*S)
                        T=[q//g for q in S]
                        if not all(cover(q,blocks) for q in T):continue
                        stats['primitive_cover_extensions']+=1
                        if best is None or len(S)<best['K']:
                            best=dict(K=len(S),A=[P[i] for i in A],B=[P[j] for j in B],q=f,gcd=g,palette=T)
                        if stop_after and stats['balanced_anchor_extensions']>=stop_after:return stats,best,False
    return stats,best,True

def main():
    results=[]
    for W in (6,7,8,9,10,11):
        for blocks in (((5,13),(17,29)),((5,13,17),(29,37,41))):
            stat,F=forms(W,blocks);print(W,blocks,stat,len(F),flush=True)
            rec=dict(W=W,blocks=blocks,triples=dict(stat),forms=len(F),scopes=[])
            for n in (4,5,6,8):
                total=Counter();best=None;complete=True
                for f in F:
                    st,b,ok=anchored(W,f,blocks,n,stop_after=100000)
                    total.update(st);complete &= ok
                    if b and (best is None or b['K']<best['K']):best=b
                print(' n',n,total,best and best['K'],complete,flush=True)
                rec['scopes'].append(dict(n=n,stats=dict(total),best=best,complete=complete))
            results.append(rec)
            with open('triple_results.json','w') as fh:json.dump(results,fh,indent=2)
if __name__=='__main__':main()
