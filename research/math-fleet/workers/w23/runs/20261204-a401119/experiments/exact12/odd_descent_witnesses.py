#!/usr/bin/env python3
"""Replay nine odd-descent witnesses in F2[X]/(1+X+...+X^12), for A401119 n=12.
This is finite arithmetic evidence. The canonical transfer is a separate Lean obligation.
"""
import json

MOD = 8191
CASES = {686: [41,101,251], 190: [283,367], 832: [397],
         2692: [187], 3608: [671], 3656: [157]}

def long_mul(a,b):
    p=0
    while b:
        if b&1: p ^= a
        b >>= 1
        a <<= 1
    while p.bit_length()>12: p ^= MOD << (p.bit_length()-13)
    return p

def cyclic_mul(a,b):
    counts=[0]*13
    for i in range(12):
        for j in range(12):
            counts[(i+j)%13] ^= ((a>>i)&1)*((b>>j)&1)
    return sum((counts[i]^counts[12])<<i for i in range(12))

def pos_pow(mul,a,k):
    v=1
    for bit in bin(k)[2:]:
        v=mul(v,v)
        if bit=="1": v=mul(v,a)
    return v

def replay():
    record=[]
    for x,ds in CASES.items():
        for d in ds:
            copies=[]
            for mul in (long_mul,cyclic_mul):
                pw=lambda a,k:pos_pow(mul,a,k)
                dx=pw(x^1,d)^pw(x,d)
                obstruction=pw(x,16)^x
                inv=pw(obstruction,4094)
                assert pw(dx,16)==dx and mul(obstruction,inv)==1
                copies.append((dx,obstruction,inv))
            assert copies[0]==copies[1]
            out,obstruct,inv=copies[0]
            record.append(dict(d=d,x=x,output=out,x16_plus_x=obstruct,nonzero_inverse=inv))
    assert len({r["d"] for r in record})==9
    return {"dimension":12,"subfield_degree":4,"relative_degree":3,"basis_modulus":MOD,
            "interpretation":"x is not fixed by the 16th-power map, but its normalized derivative is fixed",
            "witnesses":sorted(record,key=lambda r:r["d"]),"independent_multipliers":2,
            "kernel_verified":False}
if __name__=="__main__":print(json.dumps(replay(),indent=2))
