"""Bound small-prime valuations of any continued 53791 support.

Run from a math-work checkout or pass paths to the existing independent verifier,
catalogue, and its low-pattern receipt. All arithmetic in the optimization is integral.
"""
import argparse
import hashlib
import json
from pathlib import Path
from functools import cache
import runpy

DEFAULT=Path("research/erdos1052/prime41-tail")
BASE=(3,5,7,13,127,163,1303,3301,3361,8191)
C=10**12
LOW=10**9

def valuation(n, base):
    exponent=0
    while n%base==0:
        n//=base
        exponent+=1
    return exponent

def compute(children,patterns):
    primes=sorted(children)
    lookup={p:i for i,p in enumerate(primes)}
    bit=lambda p: 1<<lookup[p]
    def ids(mask):
        while mask:
            m=mask&-mask
            yield m.bit_length()-1
            mask-=m
    direct=[sum(bit(q) for q in children[p]) for p in primes]
    need=[]
    for j in range(len(primes)):
        m=1<<j
        for k in ids(direct[j]):m |= need[k]
        need.append(m)
    def compatible(m):
        used=bit(5)
        for j in ids(m):
            if used & direct[j]:return False
            used |= direct[j]
        return True
    def decode(m):return [primes[i] for i in ids(m)]
    low=sum(bit(p) for p in primes if p<=LOW)
    high=[p for p in primes if p>LOW]
    weights=[[valuation(p+1,t) for p in primes] for t in (2,41)]
    results=[]
    for row in patterns:
        included=sum(bit(p) for p in row)
        proto=0
        for p in high:
            j=lookup[p]
            if not need[j]&low&~included and compatible(included|need[j]):
                proto|=1<<j
        initial=included|proto
        allowed=list(ids(proto))
        forbidden={i:sum(1<<j for j in allowed if not compatible(included|need[i]|need[j])) for i in allowed}
        followers={i:sum(1<<j for j in allowed if need[j]&(1<<i)) for i in allowed}
        row_result={"low":row,"candidate_high":len(allowed),"weights":{}}
        for base,weight in zip((2,41),weights):
            @cache
            def score(mask):return sum(weight[i] for i in ids(mask))
            visits=0
            best=-1
            witness=0
            def search(chosen,open_bits):
                nonlocal visits,best,witness
                visits+=1
                total=score(chosen)
                if total>best:
                    best,witness=total,chosen
                if total+score(open_bits)<=best:return
                # A positive-weight insertion suffices for a better solution.
                # Zero-weight dependencies enter with their requiring vertex.
                choices=[i for i in ids(open_bits) if weight[i]]
                if not choices:return
                i=max(choices,key=lambda j:(score(open_bits&forbidden[j]),weight[j],j))
                additions=need[i]&~chosen
                assert additions & ~open_bits == 0
                search(chosen|additions,open_bits&~(forbidden[i]|additions))
                search(chosen,open_bits&~followers[i])
            search(included,proto)
            assert compatible(witness) and all(need[j]&~witness==0 for j in ids(witness))
            row_result["weights"][str(base)]={"certified_upper":best,
              "supplier_only_witness":decode(witness),"nodes":visits,
              "unconstrained_upper":score(initial)}
        results.append(row_result)
    return results

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verifier",type=Path,default=DEFAULT/"support-continuations-2119/verify53791-independent.py")
    p.add_argument("--catalogue",type=Path,default=DEFAULT/"source-certificate.json")
    a=p.parse_args()
    imp=runpy.run_path(str(a.verifier))
    raw=a.catalogue.read_bytes()
    c=imp["catalogue"](json.loads(raw))
    receipt=imp["audit"](c)
    baseline=set(BASE)|{53791}|set(receipt["additional_forced"])
    patterns=[sorted(baseline|set(row)) for row in receipt["residual_patterns"]]
    out=compute(c,patterns)
    print(json.dumps({"source_sha256":hashlib.sha256(raw).hexdigest(),
      "cutoff":C,"low_cutoff":LOW,"predicate":"downward closure and unique ordinary suppliers",
      "maximum_small_2_valuation":max(r["weights"]["2"]["certified_upper"] for r in out),
      "maximum_small_41_valuation":max(r["weights"]["41"]["certified_upper"] for r in out),
      "rows":out},indent=2,sort_keys=True))
if __name__=="__main__":main()
