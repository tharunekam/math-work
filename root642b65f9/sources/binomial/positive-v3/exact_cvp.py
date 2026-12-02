#!/usr/bin/env python3
"""Exact row-147 affine-sphere enumerator and capped-L1 support-cut replay.

The input basis is checked against Pascal/Fibonacci arithmetic. Normal mode
uses an optional floating-point oracle only to propose integer directions.
Replay mode does not import NumPy. An unlisted node enumerates its entire
exact integer interval. A node limit yields UNKNOWN and never a certificate.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path
import time


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def determ(a):
    a = [r[:] for r in a]
    prev, sign = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            p = next((i for i in range(k+1,len(a)) if a[i][k]), None)
            if p is None:
                return 0
            a[k], a[p] = a[p], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j] = (pivot*a[i][j]-a[i][k]*a[k][j])//prev
        prev = pivot
    return sign*a[-1][-1]


def orthogonal_rows(kernel):
    gram_dets, vectors = [1], []
    for row in kernel:
        v = row[:]
        for i, h in enumerate(vectors):
            coef = dot(row,h)
            v = [(gram_dets[i+1]*z-coef*b)//gram_dets[i] for z,b in zip(v,h,strict=True)]
        nd = dot(row,v)
        assert nd>0 and dot(v,v)==gram_dets[-1]*nd
        assert all(dot(v,o)==0 for o in vectors)
        gram_dets.append(nd)
        vectors.append(v)
    return gram_dets, vectors


def support(d, budget):
    ab = sorted(map(abs,d), reverse=True)
    pairs, odd = divmod(budget,2)
    return 2*sum(ab[:pairs])+(ab[pairs] if odd else 0)


class Limit(Exception): pass
class Found(Exception): pass


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    base=Path(__file__).resolve().parent
    parser.add_argument('--basis',type=Path,default=base/'row147-basis.json')
    parser.add_argument('--free',type=int,default=18,help='free first k basis coordinates; remaining coordinates fixed at control52')
    parser.add_argument('--radius-sq',type=int,default=101)
    parser.add_argument('--budget',type=int,default=51)
    parser.add_argument('--nodes',type=int,default=3000000)
    parser.add_argument('--support',choices=['off','radial','guided'],default='guided')
    parser.add_argument('--emit-table',type=Path,help='write exact Gram recurrence table for optional native sphere count and exit')
    parser.add_argument('--cert',type=Path)
    parser.add_argument('--replay',type=Path)
    args=parser.parse_args()
    if not __debug__: raise SystemExit('Assertions must be enabled.')
    saved=json.loads(args.replay.read_bytes()) if args.replay else None
    if saved:
        args.free,args.radius_sq,args.budget,args.support=saved['free'],saved['radius_sq'],saved['budget'],saved['support']
    blob=args.basis.read_bytes(); basis=json.loads(blob); basis_digest=sha256(blob).hexdigest()
    if saved: assert saved['basis_sha256']==basis_digest and saved['status'] in ('EXHAUSTED','WITNESS')
    n=basis['n']; K=basis['kernel']; r=basis['reference']; witness=basis['control52'];m=len(K)
    assert n==147 and m==73 and all(len(k)==74 for k in K)
    W=[comb(n,i) for i in range(74)];T,z=0,1
    for _ in range(n):T,z=z,T+z
    assert dot(W,r)==T==dot(W,witness) and sum(map(abs,witness))==52 and max(map(abs,witness))<=2
    assert all(dot(W,k)==0 for k in K) and abs(determ([k[1:] for k in K]))==1
    d,H=orthogonal_rows(K); assert d[-1]==dot(W,W)
    C=[[dot(k,h) for h in H] for k in K];rb=[dot(r,h) for h in H]
    control=[0]*m;res=[y-x for x,y in zip(r,witness,strict=True)]
    for j in range(m-1,-1,-1):
        h=dot(res,H[j]);assert h%d[j+1]==0
        control[j]=h//d[j+1];res=[x-control[j]*e for x,e in zip(res,K[j],strict=True)]
    assert not any(res)
    free=args.free;assert 0<=free<=m and 0<=args.budget<=147 and args.radius_sq>=0
    affine=[x+sum(control[k]*K[k][i] for k in range(free,m)) for i,x in enumerate(r)]
    suffix=control[free:];basebeta=[rb[j]+sum(C[k][j]*control[k] for k in range(free,m)) for j in range(free)]
    support_on=args.support!='off';guided=args.support=='guided';oracle=None
    if guided and not saved:
        import numpy as np
        V=np.linalg.qr(np.asarray(K,dtype=float).T,mode='complete')[0]
        oracle=[V[:,k:] for k in range(free+1)]
    def project(h0,k):
        v=list(h0)
        for i in range(k):
            coef=dot(h0,H[i]);v=[(d[i+1]*a-coef*b)//d[i] for a,b in zip(v,H[i],strict=True)]
        return v
    groot=project(affine,free);initial=dot(affine,groot);assert dot(groot,groot)==d[free]*initial
    if args.emit_table:
        table=[[free,initial],d[:free+1],basebeta]+[C[j][:j] for j in range(free)]
        args.emit_table.write_text('\n'.join(' '.join(map(str,row)) for row in table)+'\n')
        return
    cuts=dict(saved['proposed_cut_seeds']) if saved else {};used=set();counts=Counter();ys=[0]*free;found=None
    def verify_separation(k,h,L):
        # Confirm the single inequality that rules out this complete affine cell,
        # independently of Gram projections, floating guidance, and branch radius.
        assert all(dot(h,row)==0 for row in K[:k])
        actual=dot(h,affine)+sum(ys[j]*dot(h,K[j]) for j in range(k,free) if ys[j])
        assert L==actual and abs(L)>support(h,args.budget)
    def visit(k,A,betas,g):
        nonlocal found
        counts['nodes']+=1
        if counts['nodes']>args.nodes:raise Limit
        if A>args.radius_sq*d[k]:counts['norm_cut']+=1;return
        if support_on and A>support(g,args.budget):
            verify_separation(k,g,A)
            counts['radial_cut']+=1;return
        key=','.join(map(str,ys[k:])) if guided else ''
        if guided and k and (not saved or key in cuts):
            seed=cuts.get(key)
            if not saved and A>max(1,9*args.budget//10)*d[k]:
                u=np.asarray([float(z/d[k]) for z in g]);norm=np.linalg.norm(u);u/=norm;v=u.copy();V=oracle[k]
                for it in range(9):
                    ab=np.abs(v);idx=np.argsort(ab)[::-1];pairs,odd=divmod(args.budget,2);vv=np.zeros(74)
                    vv[idx[:pairs]]=2*np.sign(v[idx[:pairs]])
                    if odd: vv[idx[pairs]]=np.sign(v[idx[pairs]])
                    if norm>np.dot(v,vv)+0.015:
                        seed=np.rint(v*512).astype('int64').tolist();break
                    grad=V@(V.T@vv);grad-=np.dot(grad,u)*u;v-=(.06/(1+.11*it))*grad
            if seed is not None:
                h=project(seed,k);L=dot(g,seed)
                if abs(L)>support(h,args.budget):
                    verify_separation(k,h,L)
                    cuts[key]=seed;used.add(key);counts['guided_cut']+=1;return
                assert not saved, 'recorded separating direction fails the exact test'
        if k==0:
            x=[a+sum(y*b[i] for y,b in zip(ys,K[:free],strict=True)) for i,a in enumerate(affine)]
            assert dot(W,x)==T and dot(x,x)==A
            counts['points_in_sphere']+=1
            if max(map(abs,x))<=2 and sum(map(abs,x))<=args.budget:
                found=x;raise Found
            return
        j=k-1;beta=betas[j];den=d[k];rad=isqrt(d[j]*(args.radius_sq*den-A));lo=-((rad+beta)//den);hi=(rad-beta)//den
        if hi<lo:counts['empty_integer_interval']+=1
        for y in range(lo,hi+1):
            ys[j]=y;v=beta+y*den;num=d[j]*A+v*v;assert num%den==0
            ng=[(d[j]*a+v*b)//den for a,b in zip(g,H[j],strict=True)] if support_on else None
            nb=betas if y==0 else [a+y*b for a,b in zip(betas[:j],C[j][:j],strict=True)]
            visit(j,num//den,nb,ng)
        ys[j]=0
    start=time.monotonic()
    try:visit(free,initial,basebeta,groot);status='EXHAUSTED'
    except Found:status='WITNESS'
    except Limit:status='UNKNOWN'
    result={'free':free,'radius_sq':args.radius_sq,'budget':args.budget,'support':args.support,'basis_sha256':basis_digest,'fixed_suffix':suffix,'status':status,'counts':dict(counts),'proposed_cut_seeds':[[key,cuts[key]] for key in sorted(cuts)],'witness':found}
    if saved:
        assert result==saved and used==set(cuts),'replay differs from the stored complete result'
    if args.cert and status!='UNKNOWN':args.cert.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({'status':status,'free':free,'radius_sq':args.radius_sq,'budget':args.budget,'counts':dict(counts),'seconds':round(time.monotonic()-start,3),'replayed':bool(saved),'found_known_52':found==witness,'certificate_bytes':args.cert.stat().st_size if args.cert and status!='UNKNOWN' else None}),flush=True)


if __name__=='__main__':main()
