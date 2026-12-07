"""Reconstruct the original capacities, all physical halves, the strict slack and the exact coverage."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from math import comb
import hashlib,json,lzma,subprocess,tempfile
import numpy as np
here=Path(__file__).resolve().parent

def rank_mod_prime(rows,prime=65521):
    base={}
    for source in rows:
        row=[int(v)%prime for v in source]
        for pivot,old in sorted(base.items()):
            if row[pivot]:
                z=row[pivot];row=[(x-z*y)%prime for x,y in zip(row,old)]
        if not any(row):continue
        pivot=next(j for j,x in enumerate(row) if x)
        factor=pow(row[pivot],-1,prime)
        base[pivot]=[(v*factor)%prime for v in row]
        if len(base)==len(row):break
    return len(base)

def totals(members,ks):
    terms={}
    for mask in members:
        update=defaultdict(int);update[mask]+=1
        for known,sign in terms.items():
            common=known&mask
            if common:update[common]-=sign
        for common,sgn in update.items():
            terms[common]=terms.get(common,0)+sgn
            if terms[common]==0:del terms[common]
    histogram=defaultdict(int)
    for common,sgn in terms.items():histogram[common.bit_count()]+=sgn
    return {k:sum(sgn*comb(size,int(k)) for size,sgn in histogram.items() if size>=int(k))for k in ks}

def unpack(path,digest):
    raw=path.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==digest
    return np.frombuffer(lzma.decompress(raw),dtype='<u2')

def check(root,rec,path):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==rec['rays_sha256']
    lines=raw.splitlines();n,k=map(int,lines[0].split());assert n==rec['source_rays'] and k==12
    adj=np.array(list(map(int,lines[1].split())));assert list(adj)==[600,624,1200,1185,263,270,2179,332,2736,1283,2572,1344]
    A=(adj[:,None]>>np.arange(k))&1
    V=np.array([list(map(int,line.split())) for line in lines[2:]],dtype=np.int64)
    assert V.shape==(n,k) and V.min()>=0 and V.sum(1).max()<=300
    C=unpack(here/(root+'-physical-choices.xz'),rec['archive_sha256']).reshape((16,n))
    Z=unpack(here/(root+'-scalings.xz'),rec['scale_sha256'])
    ptr=0;members=[];paired=0
    for c,proof in zip(C,rec['hulls'],strict=True):
        take=c!=65535;W=V[take];mass=W.sum(1)
        assert len(W)==proof['rays'] and rank_mod_prime(W)==proof['rank']==12
        m,pivot=np.divmod(c[take].astype(np.int64),13)
        assert m.max()<4096 and np.all((m>>pivot)&1==0)
        y=2*W*((m[:,None]>>np.arange(12))&1)
        j=np.flatnonzero(pivot!=12);y[j,pivot[j]]=(mass-y.sum(1))[j]
        assert np.all((0<=y)&(y<=2*W)) and np.array_equal(y.sum(1),mass)
        neigh=y@A
        z=Z[ptr:ptr+len(W)].astype(np.int64);ptr+=len(W)
        assert z.min()>=1 and z.max()<=2048
        t=int(proof['scaled_gap']);assert 0<t<200000
        for start in range(0,len(W),80):
            stop=min(len(W),start+80);rows=np.arange(start,stop);ix=np.arange(len(rows))
            products=mass[start:stop,None]*mass
            q=4*products-25*y[start:stop]@neigh.T
            assert q.min()>=0 and np.all(q[ix,rows]>0)
            q=q*10**7-200*t*products
            diag=q[ix,rows].copy();q[ix,rows]=0
            bad=np.maximum(0,-q)
            assert int(max(np.max(bad)*len(W),np.max(np.abs(diag))))*int(z.max())<2**63
            assert np.all(diag*z[rows]>=bad@z)
        members.append(sum(1<<int(i)for i in np.flatnonzero(take)))
        count=len(W)*(len(W)+1)//2;assert count==proof['mixed'];paired+=count
    assert ptr==len(Z) and totals(members,rec['covered_subsets'])==rec['covered_subsets']
    return paired

if __name__=='__main__':
    proof=json.loads((here/'strict-hulls.json').read_bytes())
    with tempfile.TemporaryDirectory()as tmp:
        subprocess.run(['node',here.parent/'two-generator-cones/emit-original-rays.mjs',tmp],check=True)
        for root,rec in proof.items():
            count=check(root,rec,Path(tmp)/('rays-'+root+'.txt'))
            print(root,'verified physical mixed comparisons',count,'four-generator subsets',rec['covered_subsets']['4'],flush=True)
