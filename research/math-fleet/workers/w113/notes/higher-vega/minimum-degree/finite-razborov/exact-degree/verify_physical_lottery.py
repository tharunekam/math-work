"""Verify every capacity, half mass, and polarized inequality using Python integers."""
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

def check(host,packet):
    h=json.loads(host.read_bytes()); a=json.loads(packet.read_bytes())
    assert all(h[k]==a[k] for k in ('i','c','p'))
    V=h['vertices']; A=h['A']; n=len(A); m=len(V)
    edges=[(i,j)for i,row in enumerate(A)for j in range(i)if row[j]]
    num=[[0]*(i+1) for i in range(m)]
    weight=0
    for col in a['lottery']:
        k=col['weight']; Z=col['twice_physical_units']; assert type(k) is int and k>0 and len(Z)==m
        weight+=k
        for v,x in zip(V,Z):
            assert len(x)==n and sum(x)==v['den']
            assert all(type(y)is int and 0<=y<=2*c for y,c in zip(x,v['num']))
        for i,x in enumerate(Z):
            for j in range(i+1):
                y=Z[j]
                num[i][j]+=k*sum(x[u]*y[v]+x[v]*y[u] for u,v in edges)
    assert weight==a['weight_sum']
    rows=[(F(num[i][j],8*weight*V[i]['den']*V[j]['den']),i,j) for i in range(m) for j in range(i+1)]
    bound,ri,rj=max(rows)
    assert bound==F(a['upper_num'],a['upper_den']) and bound<F(1,50)
    return dict(i=h['i'],c=h['c'],p=h['p'],original_vertices=n,capacity_generators=m,unweighted_host_edges=len(edges),policies=len(a['lottery']),endpoint_halves=m*len(a['lottery']),integer_polar_checks=len(rows),exact_upper=str(bound),margin=str(F(1,50)-bound),worst_pair=[ri,rj],source_sha256=hashlib.sha256(host.read_bytes()).hexdigest(),lottery_sha256=hashlib.sha256(packet.read_bytes()).hexdigest())

if __name__=='__main__':
    h,p=map(Path,sys.argv[1:]); print(json.dumps(check(h,p),indent=2))
