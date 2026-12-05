"""Replay every residue case in a common quadratic tower, with separate Frobenius recurrence."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv,json,runpy
import numpy as np
ROOT=Path(__file__).resolve().parent
V=runpy.run_path(str(ROOT.parent/'fixed-cores-finite/verify.py'))
def base(p,low):
    q=1<<p;mod=V['check_mod'](p,low)
    for g in range(2,q):
        u=1;ex=[]
        while u!=1 or not ex:
            ex.append(u);u=V['mul'](u,g,mod)
        if len(ex)==q-1:break
    assert len(ex)==q-1
    log=np.zeros(q,dtype=np.int64)
    for i,x in enumerate(ex):log[x]=i
    E=np.array(ex+ex,dtype=np.int64)
    def mul(x,y):return np.where((x!=0)&(y!=0),E[log[x]+log[y]],0)
    return q,mod,E,log,mul

def verify(path):
    with path.open() as f:rows=list(csv.DictReader(f))
    found=Counter();fail=Counter();expected=set()
    for p in (3,5,7,11,13):
        entries=[r for r in rows if int(r['p'])==p]
        assert len({int(r['low']) for r in entries})==1
        q,mod,E,logs,mul=base(p,int(entries[0]['low']));z=np.arange(q,dtype=np.int64)
        image=mul(z,z)^z
        eta=min(set(range(q))-set(image.tolist()))
        low=np.zeros(q,dtype=np.int64);high=np.zeros(q,dtype=np.int64)
        low[image]=z;low[image^eta]=z;high[image^eta]=1
        assert np.all((mul(low,low)^low^mul(eta,high))==z)
        indexed={(int(r['s_mod_2p']),int(r['k_mod_3p'])):r for r in entries}
        def tower_mul(u,v,x,y):
            z=mul(u,x);v1=mul(v,y)
            return z^mul(eta,v1),mul(u^v,x^y)^z
        for s in range(2,2*p,2):
            F=np.where(z!=0,E[(logs*(2**s%(q-1)))%(q-1)],0)
            eta_sum=0;term=eta
            for j in range(s):eta_sum^=term;term=V['mul'](term,term,mod)
            U0=np.ones(q,dtype=np.int64);U1=np.zeros(q,dtype=np.int64)
            W0=U0.copy();W1=U1.copy()
            for k in range(1,3*p):
                # Multiply the s-th Frobenius of x^d by x, and do the same for x+1.
                U0,U1=tower_mul(F[U0]^mul(F[U1],eta_sum),F[U1],low,high)
                W0,W1=tower_mul(F[W0]^mul(F[W1],eta_sum),F[W1],low^1,high)
                if k%3==0 or k%p in (0,1):continue
                expected.add((p,s,k))
                r=indexed[s,k]
                assert int(r['d_mod'])==(sum(1<<(s*j) for j in range(k))%(q*q-1))
                assert np.all(U1==W1)
                counts=np.bincount(U0^W0,minlength=q)
                b,one,example=map(int,(r['output'],r['roots'],r['representative']))
                assert max(counts)==int(r['local_max'])
                if one:
                    assert 1<b<q and int(counts[b])==one and int((U0^W0)[example])==b
                    assert one==1 or one>=3
                    found[p,k%3]+=1
                else:
                    assert all(int(v) in (0,2) for v in counts[2:])
                    fail[p,k%3]+=1
    assert len(expected)==len(rows)
    density=[]
    for t in (1,2):
        missed=Fraction(1)
        for p in (3,5,7,11,13):
            missed*=1-Fraction(found[p,t],9 if p==3 else p*p)
        density.append(missed)
    hit=1-sum(density)/2
    return {'checked_rows':len(rows),'certified_rows':sum(found.values()),'unresolved_rows':sum(fail.values()),
            'coverage_fraction':str(hit),'coverage_proportion':float(hit),'half_field_degrees':[3,5,7,11,13]}
if __name__=='__main__':print(json.dumps(verify(ROOT/'repunit.csv'),indent=2))
