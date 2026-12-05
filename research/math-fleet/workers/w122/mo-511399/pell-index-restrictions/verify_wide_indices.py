"""Independently certify the vertical sieve with periodic bit sets and exact matrix powers."""
from functools import lru_cache
from math import gcd,isqrt,lcm
from pathlib import Path
import hashlib,json,sys
import numpy as np
from verify_indices import states,filter_values,primes

def verify_base(doc):
    L=doc['period'];H=doc['height'];allbits=(1<<L)-1
    alive={x:allbits for x in range(1,H+1)}
    for m in doc['moduli']:
        seq=states(m);P=len(seq);assert L%P==0;rep=allbits//((1<<P)-1)
        residues={x%m for x in alive}; masks={}
        for r in residues:
            yes=filter_values(seq,r,m)
            bits=int.from_bytes(np.packbits(yes,bitorder='little').tobytes(),'little')
            masks[r]=bits*rep
        alive={x:(v&masks[x%m]) for x,v in alive.items() if v&masks[x%m]}
    expected={}
    for x,bits in alive.items():
        inds=[];k=bits
        while k:
            z=k&-k;inds.append(z.bit_length()-1);k-=z
        expected[x]=(len(inds),gcd(L,*inds),min(inds))
    assert expected=={x:(c,g,f) for x,c,g,f in doc['survivors']}
    return {x:v[1] for x,v in expected.items()}

def multiply(z,w,m):
    return ((z[0]*w[0]+2*z[1]*w[1])%m,(z[0]*w[1]+z[1]*w[0])%m)

def term(n,m):
    M=24*m;s=(3,1);u=(17,12)
    while n:
        if n&1:s=multiply(s,u,M)
        u=multiply(u,u,M);n//=2
    return ((s[0]-3)%M)//24

@lru_cache(maxsize=None)
def moduli(L,M):
    raw=primes(M)|{64,81,125,49,121,169,27,25,16,8,4,9}
    return [m for m in sorted(raw) if term(L,m)==0 and term(L+1,m)==3%m]

def verify_period(doc,initial,M):
    L=doc['period'];mods=moduli(L,M)
    assert len(mods)==doc.get('accepted_moduli',len(doc.get('moduli',[])))
    rows={x:(c,g) for x,c,g,*_ in doc.get('residues',doc.get('survivors',[]))}
    assert set(rows)<=set(initial)
    ans={}
    for x,g0 in initial.items():
        if x==24 and x not in rows:continue
        a=np.arange(0,L,g0,dtype=np.int64)
        for m in mods:
            seq=states(m);a=a[filter_values(seq[a%len(seq)],x,m)]
            if len(a)==1 and a[0]==0:break
        target=(len(a),gcd(L,*map(int,a)))
        assert target==rows.get(x,(0,L)),(x,L,target,rows.get(x))
        if len(a):ans[x]=target[1]
    return ans

def main():
    wide=sys.argv[1]=='wide';base_path='pell-indices-widebase.json' if wide else 'pell-indices2520.json'
    initial=verify_base(json.loads(Path(base_path).read_text()));print('replayed via periodic bit sets',base_path,len(initial),flush=True)
    if wide:
        d=json.loads(Path('pell-indices27720.json').read_text());initial=verify_period(d,initial,6000)
    initial.pop(24);combined=initial.copy();files=sorted(Path('.').glob('wide-index-factor-*.json' if wide else 'index-factor-*.json'))
    assert len(files)==25
    for f in files:
        d=json.loads(f.read_text());ds=verify_period(d,initial,20000)
        for x,g in ds.items():combined[x]=lcm(combined[x],g)
        print('replayed',d['period'],flush=True)
    assert all(isqrt(x+1)**2==x+1 for x in combined)
    result=dict(maximum_height=262144 if wide else 65536,number_secondary_heights=len(combined),
       common_required_index_divisor=gcd(*combined.values()),minimum_nonzero_index=min(combined.values()),
       required_index_divisors=combined)
    out='wide-index-conclusion.json' if wide else 'index-conclusion.json'
    Path(out).write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
