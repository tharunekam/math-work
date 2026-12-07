"""Independently replay every chosen physical endpoint and the homogeneous binary quadratic criterion."""
import hashlib,json,lzma
from pathlib import Path
import numpy as np
from verify_deficient_cover import read,PINS
from verify_pentagon_class_floors import ADJ,SITES
ROOT=Path(__file__).resolve().parent
SHA={2:'1b00aaf8e470689ddc9c66dcaa6a5ba966b17ab6e4db0755e6cd62c5da7b8d74',
     34:'38fef41f9d606ba11af879c29e71680ab4299c334a3aefcb8b7b2ab7c4b16e61'}

def common_pentagon(a,b):
    occupied=[i for i in range(12) if a[i] or b[i]]
    active=sum(1<<i for i in occupied)
    groups={}
    for i in occupied:groups.setdefault(active & ADJ[i],[]).append(i)
    assert len(groups)==5
    for row,group in groups.items():
        assert 5*sum(a[i] for i in group)==sum(a) and 5*sum(b[i] for i in group)==sum(b)
        neighbors=0
        for other in groups.values():
            flags={bool(row & 1<<j) for j in other}
            assert len(flags)==1
            neighbors+=next(iter(flags))
        assert neighbors==2 and not any(row & 1<<i for i in group)
    return [sum(1<<i for i in g) for g in groups.values()]

def verify(flag):
    raw=lzma.decompress((ROOT/f'classified-{flag}.pairs.xz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==SHA[flag]
    records=np.frombuffer(raw,dtype='<u2').reshape((-1,2))
    source=read(f'sharp-joins-{flag}.json',PINS[flag]);assert tuple(source['sites'])==SITES
    V=np.asarray(source['extremeRays'],np.int64);S=V.sum(axis=1);n=len(V);M=int(S.max())
    assert len(records)==n*(n+1)//2 and (29*M*M)**2<2**63
    A=np.array([[m>>i&1 for i in range(12)] for m in ADJ],np.int64);bits=np.arange(12)
    pointer=straight=curved=0;balanced=[]
    def endpoints(v,t,c):
        m,k=np.divmod(c.astype(np.int64),13)
        assert np.all(m<4096) and not np.any((m>>k)&1)
        y=2*v*((m[:,None]>>bits)&1);y+=(k[:,None]==bits)*(t-y.sum(axis=1))[:,None]
        assert np.all((0<=y)&(y<=2*v)) and np.array_equal(y.sum(axis=1),t)
        return y
    for i,vi in enumerate(V):
        ss=np.full(i+1,S[i],np.int64);ts=S[:i+1]
        codes=records[pointer:pointer+i+1];pointer+=len(codes)
        y=endpoints(vi,ss,codes[:,0]);z=endpoints(V[:i+1],ts,codes[:,1])
        dy,dz=y@A,z@A
        left=4*ss**2-25*(dy*y).sum(axis=1);right=4*ts**2-25*(dz*z).sum(axis=1)
        cross=4*ss*ts-25*(dy*z).sum(axis=1)
        assert np.all(left>=0) and np.all(right>=0)
        delta=left*right-cross*cross
        assert np.all((cross>=0)|(delta>=0))
        pos=(cross>=0)&((left>0)|(right>0)|(cross>0))
        sch=(cross<0)&(delta>0)
        straight+=int(pos.sum());curved+=int(sch.sum())
        for j in np.flatnonzero(~(pos|sch)):
            classes=common_pentagon(vi.tolist(),V[j].tolist())
            balanced.append({'pair':[i,int(j)],'physical_class_masks':classes})
    assert straight+curved+len(balanced)==pointer==len(records)
    assert all(t['pair'][0]>=t['pair'][1] for t in balanced)
    return {'flag':flag,'original_ray_source':PINS[flag],'physical_selector_table_sha256':SHA[flag],
            'generators':n,'including_singleton_segments':pointer,
            'positive_interior_by_entrywise_controls':straight,'positive_interior_by_determinant':curved,
            'balanced_entire_segment':len(balanced),'balanced_singletons':sum(r['pair'][0]==r['pair'][1] for r in balanced),
            'common_balanced_class_witnesses':balanced}
if __name__=='__main__':print(json.dumps([verify(flag)for flag in (2,34)],indent=2))
