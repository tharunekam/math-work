"""Reconstruct physical half tables and verify signed-square upper bounds with exact integers."""
import base64,hashlib,json,sys,zlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from verify_deficient_cover import read,PINS
from verify_lower_independence_slabs import clipped_generators

def verify(row):
    flag=row['flag'];cap=F(row['cap']);origin=read(f'sharp-joins-{flag}.json',PINS[flag])
    verts,nb=clipped_generators(origin,cap.numerator,cap.denominator)
    V=np.array(verts,np.int64);S=V.sum(axis=1);n,d=V.shape;M=int(S.max())
    assert n==row['rays'] and d==12 and 0<cap<=F(2,5)
    A=np.array([[m>>i&1 for i in range(d)] for m in nb],np.int64)
    assert np.array_equal(A.T,A) and np.trace(A)==0
    T=sum(w for w,*_ in row['lottery'])
    assert 2500*M*M<2**63 and 29*T*M*M<2**63
    def half(order):
        assert sorted(order)==list(range(d))
        C=2*V[:,order];rem=S[:,None]-C.cumsum(axis=1)+C
        return np.minimum(C,np.maximum(rem,0))[:,np.argsort(order)]
    fields=[]
    for w,first,second,tolerance in row['lottery']:
        assert type(w) is int and w>0 and type(tolerance) is int and 0<=tolerance<=100
        y,z=half(first),half(second);change=(y*(y@A)).sum(axis=1)-(z*(z@A)).sum(axis=1)
        y=np.where((2500*change>4*tolerance*S*S)[:,None],z,y)
        assert np.all((0<=y)&(y<=2*V)) and np.array_equal(y.sum(axis=1),S)
        fields.append((w,y,y@A))
    D=row['square_denominator'];assert type(D) is int and D>0
    sq=[]
    for c,encoded in row['signed_squares']:
        assert type(c) is int and c>0
        raw=zlib.decompress(base64.b64decode(encoded,validate=True));assert len(raw)==n
        f=np.frombuffer(raw,np.int8).astype(np.int64);assert f.min()>=-127 and f.max()<=127
        sq.append((c,f))
    assert sq and sum(c for c,f in sq)*127**2<2**63
    G=D*127**2;best=None;arg=None;count=0;bad=0
    for lo in range(0,n,32):
        hi=min(n,lo+32)
        E=sum(w*(y[lo:hi]@dy[lo:].T)for w,y,dy in fields)
        mass=S[lo:hi,None]*S[None,lo:]
        slack=4*T*mass-25*E
        corr=sum(c*f[lo:hi,None]*f[None,lo:] for c,f in sq)
        for j in range(hi-lo):
            a=slack[j,j:].tolist();b=mass[j,j:].tolist();c=corr[j,j:].tolist()
            for k,(x,y,z) in enumerate(zip(a,b,c)):
                numerator=x*G-4*T*y*z
                assert numerator>=0
                if best is None or numerator*best[1]<best[0]*y:
                    best=(numerator,y);arg=(lo+j,lo+j+k)
                bad+=x<0
            count+=len(a)
    assert count==n*(n+1)//2 and best[0]>0
    upper=(1-F(best[0],best[1]*4*T*G))/50
    return {'flag':flag,'cap':str(cap),'original_source_sha256':PINS[flag],
            'generator_sha256':hashlib.sha256(json.dumps(verts,separators=(',',':')).encode()).hexdigest(),
            'clipped_generators':n,'physical_half_tables':len(fields),'positive_squares':len(sq),
            'mixed_controls':count,'raw_controls_above_target':bad,
            'certified_upper_unordered':str(upper),'maximizing_corrected_pair':arg}

if __name__=='__main__':
    rows=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps([verify(r) for r in (rows if isinstance(rows,list) else [rows])],indent=2))
