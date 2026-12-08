#!/usr/bin/env python3
"""Exact finite replay of the small-difference stabilization lemma (not a Lean check)."""
from bisect import bisect_right
from functools import lru_cache
import json, time

G=12
@lru_cache(None)
def threshold(B):
    a=b=1; T=0
    while a<=14*(5*B+11)*b:
        a*=3; b*=2; T+=1
    return T

def cap(B): return max(threshold(B)+4*G,15+3*G)

def fibs(n):
    f=[0,1]
    for _ in range(n-1): f.append(f[-1]+f[-2])
    return f

@lru_cache(None)
def fd(n):
    if n==0:return (0,1)
    a,b=fd(n//2); c=a*(2*b-a); d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)

def eligible(i,j): return i>=2 and j>=2 and (i%3!=0 or j%3!=0)

def shifts(H):
    f=fibs(H)
    return sorted((f[i]+f[j]**2,i,j) for i in range(2,H+1) for j in range(2,H+1) if eligible(i,j))

def dictionary(H,B):
    s=sorted({v for v,_,_ in shifts(H)})
    return {y-x for k,x in enumerate(s) for y in s[k:bisect_right(s,x+B,k)]}

F=fibs(2*240+100)
def coeff(e,slot):
    a,b=F[e-1],F[e]
    if slot<2:a,b=2*b-a,2*a+b # (2 alpha-1) alpha^e
    if slot%2:a,b=-a,-b
    return a,b

def zero_cluster(group):
    a=b=0
    for e,slot in group:
        u,v=coeff(e,slot);a+=u;b+=v
    return a==0 and b==0

def compress(i,j,s,t,B):
    # d=F_s+F_t^2-F_i-F_j^2. Slot signs +,-,+,-.
    labels=sorted([(s,0),(i,1),(2*t,2),(2*j,3)])
    cursor=threshold(B); split=4
    for k,(e,slot) in enumerate(labels):
        if e>cursor+G:split=k;break
        cursor=max(cursor,e)
    high=labels[split:]
    if not high:return (i,j,s,t,0)
    assert zero_cluster(high)
    groups=[]
    for e,slot in high:
        if not groups or e-groups[-1][-1][0]>G:groups.append([])
        groups[-1].append((e,slot))
    out=[s,i,2*t,2*j]
    for group in groups:
        assert zero_cluster(group)
        M=group[0][0]; offset=12*((M-4)//12)
        for e,slot in group:out[slot]=e-offset
    assert out[2]%2==out[3]%2==0
    ss,ii,tt,jj=out[0],out[1],out[2]//2,out[3]//2
    assert (ii-i)%3==(jj-j)%6==(ss-s)%3==(tt-t)%6==0
    assert eligible(ii,jj) and eligible(ss,tt)
    assert max(ii,jj,ss,tt)<=cap(B)
    return ii,jj,ss,tt,len(groups)

def main():
    start=time.monotonic(); budgets=[0,1,2,4,8,16,32,64,128,256,512,1024,2048]; H=240; Bmax=budgets[-1]
    rows=shifts(H); vals=[v for v,_,_ in rows]; seen=set(); count=changed=clusters=0
    for k,(v,i,j) in enumerate(rows):
        for w,s,t in rows[k:bisect_right(vals,v+Bmax,k)]:
            d=w-v; seen.add(d); count+=1
            ii,jj,ss,tt,g=compress(i,j,s,t,d)
            if g:
                changed+=1;clusters+=g
                assert fd(ss)[0]+fd(tt)[0]**2-fd(ii)[0]-fd(jj)[0]**2==d
    results=[]
    for B in budgets:
        small=dictionary(cap(B),B); expected={d for d in seen if d<=B}
        assert small==expected,(B,small^expected)
        results.append({'B':B,'height_cap':cap(B),'nonnegative_difference_count':len(small),'signed_difference_count':2*len(small)-1})
    print(json.dumps({'height':H,'eligible_index_pairs':len(rows),'unordered_close_pairs_including_equal':count,'compressed_pairs':changed,'zero_clusters_checked':clusters,'rows':results,'elapsed_seconds':round(time.monotonic()-start,3),'status':'PASS'},indent=2))
if __name__=='__main__':main()
