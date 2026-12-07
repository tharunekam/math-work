#!/usr/bin/env python3
"""Shard the single factorial equality into small native-kernel checks."""
from math import factorial, isqrt, prod
from pathlib import Path
import sys

path = Path(sys.argv[1])
text = path.read_text()
primes = [p for p in range(2,7002) if all(p%d for d in range(2,isqrt(p)+1))]
assert len(primes)==901
def legendre(p):
    n,e=7001,0
    while n:
        n//=p
        e+=n
    return e
terms=[p**legendre(p) for p in primes]
assert prod(terms)==factorial(7001)
out=[]
def build(side,depth,stop,lo,n):
    if depth==stop:
        label=f"{side}{lo}"
        val=prod(range(lo,lo+n)) if side=="lhs" else prod(terms[lo:lo+n])
        fun="W84Factorial.interval" if side=="lhs" else "factorialTree"
        out.append(f"private def {label} : ℕ := {hex(val)}")
        out.append("set_option maxRecDepth 32768 in")
        out.append(f"private theorem {label}_eq : {fun} {depth} {lo} {n} = {label} := by decide +kernel")
        return label,label+"_eq"
    m=n//2
    a,ha=build(side,depth-1,stop,lo,m)
    b,hb=build(side,depth-1,stop,lo+m,n-m)
    return "("+a+" * "+b+")","(congrArg₂ Nat.mul "+ha+" "+hb+")"
def side(name,depth,stop,lo,n,fun):
    expression,proof=build(name,depth,stop,lo,n)
    out.append(f"private def {name}Product : ℕ := {expression}")
    out.append("set_option maxRecDepth 32768 in")
    out.append(f"private theorem {name}Proof : {fun} {depth} {lo} {n} = {name}Product :=\n  {proof}")
side("lhs",9,3,1,7001,"W84Factorial.interval")
side("rhs",7,0,0,901,"factorialTree")
out.append("""set_option maxRecDepth 32768 in
private theorem products_match : lhsProduct = rhsProduct := by decide +kernel

private theorem factorial_certificate :
    W84Factorial.interval 9 1 7001 = factorialTree 7 0 901 :=
  lhsProof.trans (products_match.trans rhsProof.symm)
""")
head=text.index("set_option maxRecDepth 32768 in\nprivate theorem factorial_certificate")
tail=text.index("private theorem leaf_hit",head)
text=text[:head]+"\n\n".join(out)+"\n"+text[tail:]
assert text.count("tree_hit hp 6 0 901")==1
path.write_text(text.replace("tree_hit hp 6 0 901","tree_hit hp 7 0 901",1))
