"""Build an exact bitset of odd primes, greedy Fibonacci shifts and a Lean certificate."""
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path


def make(limit):
    primes=bytearray([1])*(limit+1)
    primes[0:2]=bytes(2)
    for q in range(2,isqrt(limit)+1):
        if primes[q]:
            start=q*q
            primes[start::q]=bytes((limit-start)//q+1)
    primes[2]=0
    data=bytearray((limit+8)//8)
    for p,hit in enumerate(primes):
        if hit:
            data[p//8] |= 1<<(p%8)
    bits=int.from_bytes(data,"little")
    fib=[0,1]
    while fib[-1]<=limit:
        fib.append(fib[-1]+fib[-2])
    witnesses={}
    for s in range(2,len(fib)):
        for t in range(2,len(fib)):
            u=fib[s]+fib[t]**2
            if u<=limit-3 and (fib[s]%2 or fib[t]%2):
                witnesses.setdefault(u,(s,t))
    window=(1<<(limit+1))-1
    remaining=window^31
    rows=[]
    while remaining:
        gain,minus_u=max((((bits<<u)&remaining).bit_count(),-u) for u in witnesses)
        u=-minus_u
        if gain==0:
            raise ValueError(f"least uncovered input: {(remaining&-remaining).bit_length()-1}")
        rows.append((u,*witnesses[u]))
        remaining &= ~(bits<<u)
    union=0
    for u,s,t in rows:
        assert fib[s]+fib[t]**2==u and ((fib[s]|fib[t])&1) and s>=2 and t>=2
        union |= bits<<u
    assert ((union|31)&window)==window
    cutoff=isqrt(limit)+1
    for q in range(2,cutoff):
        k=limit.bit_length()-(q.bit_length()-1)
        assert limit<q*(1<<k)
        mask=((1<<(q*(1<<k)))-1)//((1<<q)-1)
        assert ((mask&bits)|(1<<q))==1<<q
    return bits,rows,cutoff


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit",type=int)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    assert 10<=args.limit<=2000000
    bits,rows,cutoff=make(args.limit)
    data=Path(__file__).with_name("data.template").read_text()
    source=Path(__file__).with_name("certificate.template").read_text()
    data=data.replace("LIMIT",str(args.limit)).replace("CUTOFF",str(cutoff))
    source=source.replace("LIMIT",str(args.limit)).replace("CUTOFF",str(cutoff))
    data=data.replace("BIT_LITERAL",hex(bits)).replace("ROWS",", ".join(f"({u},{s},{t})" for u,s,t in rows))
    args.out.write_text(source)
    args.out.with_name(f"BitData{args.limit}.lean").write_text(data)
    print(json.dumps(dict(lower=5,upper=args.limit,inputs=args.limit-4,odd_prime_bits=bits.bit_count(),
                          distinct_shifts=len(rows),checked_trial_divisors=cutoff-2,uncovered=0,
                          data_sha256=hashlib.sha256(data.encode()).hexdigest(),
                          lean_sha256=hashlib.sha256(source.encode()).hexdigest())))


if __name__=="__main__":
    main()
