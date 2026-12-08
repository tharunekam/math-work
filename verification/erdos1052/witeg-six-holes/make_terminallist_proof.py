"""Build elementary divisor or finite Fermat witnesses for an H3 catalog.

The checked row file directly references the terminal list in its arithmetic
certificate; the witness list covers every k and i in its exact rectangle.
"""
import argparse,gzip,json,math
from pathlib import Path

def primes_through(n):
    sieve=bytearray([1])*(n+1)
    sieve[:2]=b'\0\0'
    for k in range(2,math.isqrt(n)+1):
        if sieve[k]: sieve[k*k:n+1:k]=bytes(len(range(k*k,n+1,k)))
    return [i for i,b in enumerate(sieve) if b]

SMALL=primes_through(10000)

def cell(w,k,i,terms,extra):
    p=(1<<k)*w**i-1
    if p in terms: return (0,0)
    if p<2100 or p==w: return (1,0)
    g=math.gcd(k,i)
    if g>1:
        if i==0:
            for f in range(2,math.isqrt(k)+1):
                if k%f==0: 
                    d=(1<<f)-1
                    assert 1<d<p and p%d==0
                    return (2,d)
        else:
            d=(1<<(k//g))*w**(i//g)-1
            if 1<d<p:
                assert p%d==0
                return (2,d)
    for d in SMALL:
        if p%d==0 and d<p: return (2,d)
    if str(p) in extra:
        d=extra[str(p)]
        assert 1<d<p and p%d==0
        return (2,d)
    for a in (2,3,5,7,11):
        if pow(a,p-1,p)!=1: return (3,a)
    raise ValueError((w,k,i,p))

def getrow(path,w):
    with gzip.open(path,'rt') as f:
        for line in f:
            row=json.loads(line)
            if row['w']==w:return row
    raise ValueError(w)

def grid(row,extra):
    w=row['w'];Z=2**row['Z_exp']
    K=max(100,Z.bit_length()+12);I=max(5,(Z.bit_length()+12)//(w.bit_length()-1))
    ts=set(row['terminals'])
    return K,I,[(k,i,cell(w,k,i,ts,extra)) for k in range(1,K+1) for i in range(I+1)]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('archive',type=Path)
    p.add_argument('w',type=int)
    p.add_argument('file',type=Path)
    p.add_argument('--factor-cache',type=Path)
    p.add_argument('--literal-terms',action='store_true',help='Share a small literal terminal list during reductions; Lean checks definitional equality with the certified row.')
    p.add_argument('--find-extra-divisors',action='store_true')
    a=p.parse_args(); w=a.w
    row=getrow(a.archive,w)
    extra=json.loads(a.factor_cache.read_text()) if a.factor_cache and a.factor_cache.is_file() else {}
    K,I,entries=grid(row,extra)
    if a.find_extra_divisors:
        from sympy import factorint
        for k,i,(c,v) in entries:
            if c!=3:continue
            n=(1<<k)*w**i-1
            for d in factorint(n,limit=130000):
                if 1<d<n:
                    extra[str(n)]=int(d);break
            if a.factor_cache:
                a.factor_cache.write_text(json.dumps(extra,sort_keys=True,separators=(',',':'))+'\n')
        K,I,entries=grid(row,extra)
    counts=[sum(c==n for _,_,(c,_) in entries) for n in range(4)]
    print(w,K,I,counts,flush=True)
    def notation(c,v):
        return ('.listed','.outside',f'.divisor {v}',f'.fermat {v}')[c]
    modpow='WitegDonorFilter.powMod' if counts[3] else '(fun _ _ _ => 1)'
    imports=['public import WitegTerminalWitness',f'public import WitegPruneRow{w}']
    if counts[3]:imports.append('public import WitegDonorFilter')
    ns='WitegCatalog'+str(w)
    lines=['module','prelude','public import Init.ByCases',*imports,'@[expose] public section','namespace '+ns,'noncomputable section',
        'open WitegTerminalWitness','set_option maxRecDepth 16384','set_option maxHeartbeats 4000000',
        f'private abbrev terms := WitegPruneRow{w}.cfg.terminals']
    if a.literal_terms:
        lines[-1] = 'private def terms : List Nat := [' + ','.join(map(str,row['terminals'])) + ']'
    starts=list(range(0,K,10))
    for first in starts:
        width=min(10,K-first)
        codes=[notation(c,v) for k,i,(c,v) in entries if first<k<=first+width]
        assert len(codes)==width*(I+1)
        lines += [f'private def cells{first} : List Witness := ['+','.join(codes)+']',
                  f'private theorem audit{first} : checkAll {modpow} {w} terms (segment {w} {first} {width} {I}) cells{first} = true := by decide +kernel']
    lines += [f'theorem prime_mem {{p k i : Nat}} (hk : 1 ≤ k) (hK : k ≤ {K}) (hi : i ≤ {I})',
              f'    (h : p+1=2^k*{w}^i) (large : 2100 ≤ p) (ordinary : p ≠ {w})',
              '    (prime : ∀ d, d ∣ p → d=1 ∨ d=p)']
    if counts[3]:lines+=['    (fermat : ∀ a ∈ bases, WitegDonorFilter.powMod a (p-1) p=1)']
    lines += [f'    : p ∈ WitegPruneRow{w}.cfg.terminals := by']
    if a.literal_terms: lines.append('  change p ∈ terms')
    passes='fermat' if counts[3] else '(fun _ _ => rfl)'
    for first in starts:
        last=min(first+10,K)
        use=f'exact mem_of_checked audit{first} (mem_segment (by omega) (by omega) hi h) large ordinary prime {passes}'
        if last==K: lines.append('  '+use)
        else: lines += [f'  by_cases h{last} : k ≤ {last}', '  · '+use]
    lines += [f'#print axioms audit{n}' for n in starts]+['#print axioms prime_mem','end','end '+ns]
    a.file.write_text('\n'.join(lines)+'\n')

if __name__=='__main__':main()
