#!/usr/bin/env python3
"""Generate closed Lean interval checks and the final factorial-residue chain."""
import argparse
from hashlib import sha256
import json
from math import prod
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("intervals",type=Path)
parser.add_argument("output",type=Path)
parser.add_argument("--chunk-log",type=int,choices=range(8,16),default=15,help="maximum binary exponent per closed kernel evaluation")
args=parser.parse_args()
raw=args.intervals.read_bytes()
assert sha256(raw).hexdigest()=="f2978af2011fa00a0bc017e413b0d6e90233fd131d095b33e14ef7fe73ac34b7"
data=json.loads(raw)
modulus=int(data["modulus"]); total=int(data["combined_residue"])
blocks=data["blocks"]
assert data["factorial_argument"]==974060 and data["block_width"]==32768
assert len(blocks)==30 and modulus.bit_length()==9803
assert data["certificate_sha256"]=="c89eb964b5703b577005b046f1c22e44155365b7256b68bd4581b16d80ea4a4b"
ns="Erdos1052.Catalogue53791.Factorial"
head="namespace "+ns+"\n\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n"
tail="\nend "+ns+"\n"
out=args.output;out.mkdir(parents=True,exist_ok=True)
def emit(module,imports,body):
    src="".join(f"import {name}\n" for name in imports)+"\n"+head+body+tail
    (out/(module+".lean")).write_bytes(src.encode('utf-8'))
emit("CatalogueFactorialNumbers",["Init"],f"def modulus : Nat := {modulus}\n\ndef residue : Nat := {total}\n")
modules=[]; pos=0; previous=1
for i,row in enumerate(blocks):
    start,end=row["start"],row["end"]; val=int(row["block_product_mod"]); after=int(row["factorial_mod_end"])
    assert start==pos and row["count"]==end-start and previous*val%modulus==after
    ks=[]; current=start; dimension=1
    for part in row["dyadic_parts"]:
        k=part["k"]; assert part["start"]==current; current+=2**k;assert part["end"]==current
        dimension=dimension*int(part["product_mod"])%modulus;ks.append(k)
    assert current==end and dimension==val
    m=f"CatalogueFactorialInterval{i:02d}";modules.append(m)
    pieces=[]
    at=start
    for k in ks:
        exp=min(k,args.chunk_log)
        for _ in range(1 << (k-exp)):
            stop=at+(1 << exp)
            pieces.append((at,stop,exp,prod(range(at+1,stop+1)) % modulus))
            at=stop
    assert at==end
    accumulated=previous
    part_product=1
    declarations=[]
    chain="h"
    for j,(first,last,exp,part) in enumerate(pieces):
        new=accumulated*part%modulus
        part_product=part_product*part%modulus
        part_name=f"part_{i:02d}_{j:02d}"
        proof_name=f"advance_{i:02d}_{j:02d}"
        declarations += [f"private def {part_name} : Nat := {part}",
            f"private theorem {proof_name} (h : fac {first} % modulus = {accumulated}) :",
            f"    fac {last} % modulus = {new} :=",
            f"  residue_step (a := {first}) (b := {last}) (ks := [{exp}]) (s := {part_name})",
            "    (by decide +kernel) h (by decide +kernel) (by decide +kernel)", ""]
        chain=f"({proof_name} {chain})"
        accumulated=new
    assert part_product==val and accumulated==after
    declarations += [f"theorem step_{i:02d} (h : fac {start} % modulus = {previous}) :",
        f"    fac {end} % modulus = {after} :=", "  " + chain, ""]
    body="\n".join(declarations)
    if args.chunk_log == 15:
        body=(f"private theorem block_{i:02d} : blocksMod modulus {start} {ks} = {val} := by\n"
              "  decide +kernel\n\n"
              f"theorem step_{i:02d} (h : fac {start} % modulus = {previous}) :\n"
              f"    fac {end} % modulus = {after} :=\n"
              f"  residue_step (a := {start}) (b := {end}) (ks := {ks}) (by decide +kernel)\n"
              f"    h block_{i:02d} (by decide +kernel)\n")
    emit(m,["CatalogueFactorialBlocks","CatalogueFactorialNumbers"],body)
    pos=end;previous=after
assert pos==974060 and previous==total
proof="(by decide +kernel)"
for i in range(len(modules)):
    proof=f"(step_{i:02d} {proof})"
emit("CatalogueFactorialValue",modules,"theorem factorial_residue : fac 974060 % modulus = residue :=\n  "+proof+"\n\n#print axioms factorial_residue\n")
emit("CatalogueFactorialPrimes",["CatalogueFactorialValue","CatalogueFactorialReduction"],
     "theorem all_305_noProperDivisor : ∀ p ∈ Erdos1052.Catalogue53791.candidates,\n"
     "    Erdos1052.Support53791.Catalogue.NoProperDivisor p :=\n"
     "  candidates_noProperDivisor_of_one_residue factorial_residue\n\n#print axioms all_305_noProperDivisor\n")
print(f"Generated {len(modules)} intervals from {sha256(raw).hexdigest()}.")
