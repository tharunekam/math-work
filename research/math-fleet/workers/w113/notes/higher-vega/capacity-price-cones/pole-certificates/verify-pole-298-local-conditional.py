"""Verify the sequentially adjoined true conditional responses on an existing physical corner."""
import numpy as np


def conditional_corner(ids, extras, V, G, original, table, ref, old, joint):
    probabilities=np.array([k for _,k in original['mixture']]*2,dtype=np.int64)
    total=int(probabilities.sum()); K=len(probabilities); W=V.sum(1)
    inherited=set(old)|set(joint)
    assert {r['ray'] for r in extras}==set(ids)-inherited
    assert len(set(r['ray'] for r in extras))==len(extras)
    perm=[5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15]

    def make(row):
        i=row['ray'];d=int(row['d']);assert d>0
        f=np.zeros(K,dtype=np.int64);a=np.zeros((K,16),dtype=np.int64)
        energy=4*int(W[i])**2*total*d
        for t,m,z0 in row['conditional']:
            z=np.array(z0,dtype=np.int64)
            assert 0<=t<K and m>0 and z.shape==(16,)
            assert np.all(z>=0) and np.all(z<=2*V[i]) and z.sum()==W[i]
            energy-=25*m*int(probabilities[t])*int(z@G@z)
            f[t]+=m;a[t]+=m*z
        assert all(f==d)
        return a,d,energy

    seen={}
    for k in set(ids)&inherited:
        if k in joint: z,d,_=make(joint[k])
        else:
            z=np.concatenate((table[k],table[ref[k]][:,perm])).astype(np.int64);d=1
            assert np.all(z<=V[k]*2) and np.all(z.sum(1)==W[k])
        seen[k]=(z@G,d)
    pairs=0
    for row in extras:
        i=row['ray'];z,d,diag=make(row);assert diag>=0
        for k,(a,e) in seen.items():
            assert 29*total*int(W[i])*int(W[k])*d*e<2**62
            r=4*total*int(W[i])*int(W[k])*d*e-25*int((a*z*probabilities[:,None]).sum())
            assert r>=0
            pairs+=1
        seen[i]=(z@G,d)
    return pairs+len(extras)
