"""Generate a compact Lean proof from a checked ACTUAL ordinary row assignment.

Each digit supplies a divisor of anchor+n. A fresh native kernel independently
checks the division at every site, with no primality assumption on those digits.
"""
import argparse
from math import gcd
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify_residues import first_primes, verify

def emit(cert,output,block_size):
    verified=verify(cert)
    primes=first_primes(cert["prime_count"])
    rows=cert["residues"]
    # Everywhere on row p, anchor+site is divisible by p.
    anchor=0
    modulus=1
    for p,residue in zip(primes,rows):
        anchor+=modulus*(((-residue-anchor)*pow(modulus,-1,p))%p)
        modulus*=p
    assert all((anchor+r)%p==0 for p,r in zip(primes,rows))
    bound=primes[-1]
    size=cert["gap"]-1
    owners=[0]*(size+1)
    for p,r in zip(primes,rows):
        for s in range(r,size+1,p):
            if not owners[s]:owners[s]=p
    assert all(2<=d<=bound and (anchor+s)%d==0 for s,d in enumerate(owners) if s)
    radix=1<<bound.bit_length()
    lines=["import CoverBlock","","namespace W388Numerical"+str(cert["prime_count"]),
           "open W388CoverCertificate","","set_option maxRecDepth 100000",
           "set_option maxHeartbeats 8000000","","def anchor : Nat := "+hex(anchor),""]
    blocks=[]
    def statement(start,n):
        return f"∀ i, {start} ≤ i → i < {start+n} → HasSmallDivisor anchor {bound} i"
    for start in range(1,size+1,block_size):
        terms=owners[start:start+block_size]
        n=len(terms)
        packed=0
        for d in reversed(terms):packed=radix*packed+d
        name=f"block{start}"
        lines+= [f"private theorem {name} : {statement(start,n)} :=",
                 f"  checkBlock_sound (anchor := anchor) (cutoff := {bound}) (radix := {radix})",
                 f"    (start := {start}) (size := {n}) (packed := {hex(packed)}) (by decide +kernel)",""]
        blocks.append((name,start,n))
    level=0
    while len(blocks)>1:
        next_level=[]
        for j in range(0,len(blocks),2):
            left=blocks[j]
            if j+1==len(blocks):
                next_level.append(left);continue
            right=blocks[j+1]
            a,start,m=left;b,nextstart,n=right;assert nextstart==start+m
            name=f"span{level}_{start}"
            lines+=[f"private theorem {name} : {statement(start,m+n)} :=",
                    f"  join (start := {start}) (m := {m}) (n := {n}) {a} {b}",""]
            next_level.append((name,start,m+n))
        level+=1;blocks=next_level
    lines+= [f"theorem small_divisors : ∀ i, 1 ≤ i → i ≤ {size} → HasSmallDivisor anchor {bound} i := by",
             "  intro i lower upper",f"  exact {blocks[0][0]} i lower (by omega)","",
             "#print axioms small_divisors","","end W388Numerical"+str(cert["prime_count"]),""]
    output.write_text("\n".join(lines),encoding="utf-8")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("certificates",type=Path)
    p.add_argument("index",type=int)
    p.add_argument("output",type=Path)
    p.add_argument("--block-size",type=int,default=48)
    args=p.parse_args()
    if args.block_size<1:raise ValueError("block size must be positive")
    cert=next(x for x in json.loads(args.certificates.read_bytes()) if x["prime_count"]==args.index)
    emit(cert,args.output,args.block_size)
