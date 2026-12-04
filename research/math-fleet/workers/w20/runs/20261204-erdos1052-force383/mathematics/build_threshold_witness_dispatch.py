"""Construct a total, sound candidate-factor function for two audited DFS trees.

Every candidate (including values returned for unfamiliar inputs) must pass a
strict proper-factor test at the point of use. Neither hashing nor factor-find
needs to be trusted by a Lean proof.
"""
import base64
from collections import Counter,defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import sys

from sympy import factorint, nextprime

HERE=Path(__file__).resolve().parent
OUT=HERE/'oracle-threshold'


def write_gz(path,obj):
    raw=json.dumps(obj,separators=(',',':')).encode()
    path.write_bytes(gzip.compress(raw,mtime=0))


def factors():
    ns=set()
    for name in ['no281-b64','with281-b64']:
        ns.update(json.loads(gzip.decompress((OUT/f'{name}-fermat-hits.json.gz').read_bytes())))
    # Prefer the smallest archived factor at every key.
    out={}
    for f in sorted(HERE.glob('*composite_witnesses_v1.json.gz.base64')):
        j=json.loads(gzip.decompress(base64.b64decode(f.read_bytes())))
        for n,d in j['witnesses']:
            if n in ns and 1<d<n and n%d==0:out[n]=min(d,out.get(n,d))
    inherited=len(out)
    for n in sorted(ns-out.keys()):
        for f in factorint(n):
            d=int(f)
            if 1<d<n and n%d==0:
                out[n]=d
                break
        else:raise ValueError(f'missing a proper factor at {n}')
    assert all(1<d<n and n%d==0 for n,d in out.items()) and set(out)==ns
    write_gz(OUT/'proper-factors.json.gz',sorted(out.items()))
    return out,inherited


def build(pairs):
    n=len(pairs)
    m=int(nextprime(n*107//100))
    P=int(nextprime(n//3))
    bins=defaultdict(list)
    for x,v in pairs.items():
        q=x//P
        bins[x%P].append((q%m,q//m%(m-1)+1,v))
    seeds=[0]*P
    entries=[0]*m
    for k in sorted(bins,key=lambda k:-len(bins[k])):
        for s in range(100000):
            used={}
            for a,b,d in bins[k]:
                i=(a+b*s)%m
                if (entries[i] and entries[i]!=d) or (i in used and used[i]!=d):break
                used[i]=d
            else:break
        else:raise ValueError('no hash seed')
        seeds[k]=s
        for i,d in used.items():entries[i]=d
    def get(x):
        q=x//P
        return entries[(q%m+(q//m%(m-1)+1)*seeds[x%P])%m]
    assert all(get(x)==v for x,v in pairs.items())
    return P,m,seeds,entries


def emit_packed(name, values):
    bits=max(1,max(values).bit_length())
    chunk=32
    block=[sum(x<<(bits*j) for j,x in enumerate(values[i:i+chunk])) for i in range(0,len(values),chunk)]
    def tree(lo,hi):
        if hi-lo==1:return str(block[lo])
        mid=(lo+hi)//2
        return f'(if k < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
    return (f'private def {name} (i : ℕ) : ℕ :=\n  let k := i / {chunk}\n'
            f'  let packed : ℕ := {tree(0,len(block))}\n'
            f'  (packed >>> ({bits} * (i % {chunk}))) % {2**bits}\n'),bits,len(block)


def main():
    known,inherited=factors()
    P,m,seeds,entries=build(known)
    distinct=sorted(set(entries))
    idx={v:i for i,v in enumerate(distinct)}
    a,bs,sz=emit_packed('seedAt',seeds)
    b,be,ez=emit_packed('indexAt',[idx[d] for d in entries])
    c,bd,dz=emit_packed('factorAt',distinct)
    code='\n'.join(['import Mathlib','namespace W20FactorDispatch',a,b,c,
        f'private def candidate (n : ℕ) : ℕ :=\n  let q := n / {P}\n'
        f'  let s := seedAt (n % {P})\n'
        f'  factorAt (indexAt ((q % {m} + (q / {m} % {m-1} + 1) * s) % {m}))\n',
        'def isComposite (n : ℕ) : Bool :=\n'
        '  W20CompositeOracle.trialComposite n || W20CompositeOracle.properFactor n (candidate n)\n',
        'theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by\n'
        '  have hh : W20CompositeOracle.trialComposite n = true ∨\n'
        '      W20CompositeOracle.properFactor n (candidate n) = true := by\n'
        '    simpa only [isComposite, Bool.or_eq_true] using h\n'
        '  exact hh.elim W20CompositeOracle.trialComposite_sound W20CompositeOracle.properFactor_sound\n',
        'end W20FactorDispatch',''])
    (OUT/'FactorDispatch.lean').write_text(code)
    write_gz(OUT/'dispatch.json.gz',[P,m,seeds,entries])
    receipt={'distinct_fermat_rejections':len(known),'archived_proper_factors':inherited,
             'independently_factored':len(known)-inherited,'factor_values':len(distinct)-1,
             'factor_min':min(known.values()),'factor_max':max(known.values()),
             'first_modulus':P,'second_modulus':m,'maximum_seed':max(seeds),
             'packed_bit_widths':[bs,be,bd],'packed_words':[sz,ez,dz],
             'generated_lean_source_bytes':len(code.encode()),'source_sha256':hashlib.sha256(code.encode()).hexdigest(),
             'python_predicate':'1 < returned factor < n and n % factor == 0',
             'status':'All reconstructed factors and hash dispatch checked in Python. Lean not compiled.'}
    (OUT/'dispatch-summary.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)


if __name__=='__main__':main()
