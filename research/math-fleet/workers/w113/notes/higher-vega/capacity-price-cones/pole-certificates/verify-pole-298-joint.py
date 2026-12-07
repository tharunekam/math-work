"""Verify true conditional moments, their full negative comparison, and the resulting strict bound."""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path
import numpy as np


def main(source,prior_file,packet_file):
    original=json.loads((source/'original.json').read_bytes())
    w=np.array(original['V'],dtype=np.int64)
    graph=np.array([[v>>j&1 for j in range(16)] for v in original['G']],dtype=np.int64)
    mass=w.sum(1)
    q=np.array([v[1] for v in original['mixture']]*2,dtype=np.int64)
    total=int(q.sum()); tickets=len(q)
    prior=json.loads(prior_file.read_bytes()); packet=json.loads(packet_file.read_bytes())
    assert packet['prerequisite']==prior_file.name
    old=sorted(set(range(len(w)))-set(prior['omitted']))
    cases=packet['cases']
    added=[r['ray'] for r in cases]
    assert len(old)==13724 and len(set(added))==len(added) and not(set(old)&set(added))
    ids=old+added
    perm=[5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15]
    lookup={tuple(v):j for j,v in enumerate(w)}
    reflected=[lookup[tuple(w[i,perm])] for i in old]
    assert np.array_equal(graph,graph[np.ix_(perm,perm)])
    raw=np.memmap(source/'rows.u16',dtype='<u2',mode='r',shape=(len(w),tickets//2,16))
    z=np.zeros((len(ids),tickets,16),dtype=np.int64)
    z[:len(old)]=np.concatenate((raw[old],raw[reflected][:,:,perm]),axis=1)
    assert np.all(z[:len(old)]<=2*w[old,None,:]) and np.all(z[:len(old)].sum(2)==mass[old,None])
    den=np.ones(len(ids),dtype=np.int64)
    diag=np.zeros(len(ids),dtype=np.int64)
    for k in range(0,len(old),100):
        hi=min(k+100,len(old)); v=z[k:hi]
        diag[k:hi]=4*total*mass[old[k:hi]]**2-25*((v@graph)*v*q[:,None]).sum((1,2))
    for k,case in enumerate(cases,len(old)):
        i=case['ray']; d=int(case['d']); assert d>0
        den[k]=d; freq=np.zeros(tickets,dtype=np.int64); a=4*d*total*int(mass[i])**2
        for t,m,v in case['conditional']:
            v=np.array(v,dtype=np.int64)
            assert 0<=t<tickets and m>0 and np.all(v>=0) and np.all(v<=2*w[i]) and v.sum()==mass[i]
            freq[t]+=m; z[k,t]+=m*v
            a-=25*int(q[t])*m*int(v@graph@v)
        assert all(freq==d);diag[k]=d*a
    assert np.all(diag>0)
    weighted_mass=mass[ids]*den
    assert 29*total*int(max(weighted_mass))**2<2**53
    # All dot products are sums of nonnegative integers below the exact binary64 limit.
    h=z.reshape(len(ids),-1).astype(float)
    adj=((z@graph)*q[:,None]).reshape(len(ids),-1).T.astype(float)
    scale=np.ones(len(ids),dtype=np.int64)
    index={v:i for i,v in enumerate(ids)}
    marked=set()
    for j,t in packet['scale']:
        assert j not in marked and t>0 and j in index
        marked.add(j);scale[index[j]]=t
    gaps=diag.astype(object)*scale.astype(object)
    count=0
    active=set()
    for start in range(0,len(ids),24):
        ix=np.arange(start,min(start+24,len(ids)))
        matrix=4*total*weighted_mass[ix,None]*weighted_mass-25*(h[ix]@adj)
        rows,cols=np.nonzero(matrix<0)
        global_rows=ix[rows]
        use=global_rows>cols
        u=global_rows[use];v=cols[use];entry=matrix[rows[use],v].astype(np.int64).astype(object)
        np.add.at(gaps,u,entry*scale[v].astype(object));np.add.at(gaps,v,entry*scale[u].astype(object))
        active.update(map(int,u));active.update(map(int,v));count+=len(u)
    assert all(g>0 for g in gaps)
    inverses=[Q(total*int(m)**2*int(c),int(g)) for m,c,g in zip(weighted_mass,scale,gaps)]
    gap=1/(200*sum(sorted(inverses,reverse=True)[:16]))
    rounded=Q(int(gap*10**12),10**12)
    return dict(original=len(w),included=len(ids),physical_positions=len(ids)*(len(ids)+1)//2,
                conditional_rows=len(added),negative_unordered=count,incident_rows=len(active),
                strict_margin=str(rounded),upper_bound=str(Q(1,50)-rounded))


if __name__=='__main__':
    print(json.dumps(main(*map(Path,sys.argv[1:])),indent=2))
