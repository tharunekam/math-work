"""Compute necessary fresh row-packet costs at higher heights on the unchanged joint wheel."""

import json
from math import gcd, isqrt, prod
from pathlib import Path

from finite_packet_cost import cheapest_fresh_primes


HERE = Path(__file__).resolve().parent


def frontier(heights):
    residues = {int(k): v for k, v in json.loads((HERE/"weighted-joint-55.json").read_text()).items()}
    residues[2] = 1
    period = 10080
    full = (1 << period) - 1
    limit = (max(heights) - 3) // 2
    killed = [0]*(limit+1)
    for p, residue in residues.items():
        fibmask = {}
        a,b = 0,1
        for s in range(period):
            fibmask[a] = fibmask.get(a,0) | (1<<s)
            a,b = b,(a+b)%p
        assert (a,b)==(0,1)
        inv = [0,1]
        for i in range(2,min(p,limit+2)):
            inv.append(-(p//i)*inv[p%i]%p)
        valuation,unit = 0,1
        for t in range(1,limit+1):
            # C_t / C_(t-1) = 2(2t-1)/(t+1). Preserve the p-adic unit across carries.
            num,den = 2*(2*t-1),t+1
            while num%p==0:
                valuation+=1
                num//=p
            while den%p==0:
                valuation-=1
                den//=p
            assert valuation >= 0
            unit = unit*(num%p)*inv[den%p]%p
            cat = 0 if valuation else unit
            killed[t] |= fibmask.get((residue-cat)%p,0)
    modulus = prod(residues)
    max_rows = sum(value != full for value in killed[1:])
    # Estimate a standard-library sieve endpoint, and double if necessary.
    bound=max(100,20*max_rows)
    while True:
        sieve=bytearray(b"\x01")*(bound+1)
        sieve[:2]=b"\x00\x00"
        for i in range(2,isqrt(bound)+1):
            if sieve[i]:
                sieve[i*i::i]=b"\x00"*(((bound-i*i)//i)+1)
        fresh=[p for p in range(3,bound+1,2) if sieve[p] and modulus%p]
        if len(fresh)>=max_rows:
            break
        bound*=2
    results=[]
    for h in heights:
        t_max=(h-3)//2
        s_max=h-3
        window=full if s_max>=period else ((1<<(s_max+1))-2)
        nrows=sum(bool((~value)&window) for value in killed[1:t_max+1])
        product=prod(fresh[:nrows])
        results.append({"target_bits":h, "s_max_safe":s_max,"t_max_safe":t_max,
                        "distinct_surviving_rows":nrows,
                        "bits_of_cheapest_single_fresh_prime_per_surviving_row":product.bit_length(),
                        "largest_needed_fresh_prime":fresh[nrows-1] if nrows else None})
    return results


if __name__=="__main__":
    data=frontier([1147,2048,4096,8192,16384,32768,65536,131072])
    (HERE/"finite-height-costs.json").write_text(json.dumps(data,indent=2)+"\n")
    for row in data:
        print(row,flush=True)
