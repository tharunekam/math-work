"""Emit balanced Lean definitions for the clause table and resolution ancestry."""
from pathlib import Path
import argparse
import json


def lookup(name, values, offset, typ, default):
    def tree(begin, end, item):
        if end - begin == 1:
            return item(begin)
        mid = (begin + end) // 2
        return f"(if i < {offset+mid} then {tree(begin,mid,item)} else {tree(mid,end,item)})"

    chunk = 24
    defs = []
    for base in range(0, len(values), chunk):
        body = tree(base, min(len(values), base+chunk), values.__getitem__)
        parameter = "_i" if min(len(values),base+chunk) == base+1 else "i"
        defs.append(f"def {name}Chunk{base//chunk} ({parameter} : Nat) : {typ} :=\n  {body}\n")
    def dispatch(lo, hi):
        if hi-lo == 1:
            return f"{name}Chunk{lo} i"
        mid = (lo+hi)//2
        return f"(if i < {offset+mid*chunk} then {dispatch(lo,mid)} else {dispatch(mid,hi)})"
    n = (len(values)+chunk-1)//chunk
    body = dispatch(0,n)
    defs.append(f"def {name} (i : Nat) : {typ} :=\n  if i < {offset} ∨ {offset+len(values)} ≤ i then {default} else {body}\n")
    return "\n".join(defs)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("side",type=int)
    args=parser.parse_args(); n=args.side
    record=json.loads(Path(f"replay/chains{n}.json").read_text())
    count=len(record["originals"])
    pairs=[f"({a},{b})" for a,b in record["clauses"]]
    parents=["["+",".join(map(str,x))+"]" for x in record["chains"]]
    ns=f"Corner{n}Kernel"
    text="import ResolutionPages\n\nopen Erdos142Interval90.Resolution\nnamespace "+ns+"\n\n"
    text+=lookup("table",pairs,0,"Clause","taut")+"\n"
    text+=lookup("parents",parents,count,"List Nat","[]")+f"\nend {ns}\n"
    Path(f"Data{n}.lean").write_text(text)
    page=8
    p="import Data"+str(n)+"\n\nopen Erdos142Interval90.Resolution PentominoResolution\nnamespace "+ns+"\n\nset_option maxRecDepth 20000\nset_option maxHeartbeats 50000000\n\n"
    proofs=[]
    for base in range(0,len(parents),page):
        length=min(page,len(parents)-base)
        proofs.append(f"theorem checked{base} : (List.range {length}).all (fun j => checked table parents ({count+base}+j)) = true := by decide +kernel\n")
    Path(f"First{n}.lean").write_text(p+proofs[0]+"\nend "+ns+"\n")
    p+="\n".join(proofs)
    p+=f"\ntheorem no_assignment (v : Valuation) (initial : ∀ i < {count}, Sat v (table i)) : False := by\n"
    prev="initial"
    for base in range(0,len(parents),page):
        length=min(page,len(parents)-base)
        p+=f"  have p{base} : ∀ i < {count+base+length}, Sat v (table i) := page {prev} checked{base}\n"
        prev=f"p{base}"
    p+=f"  have last := {prev} {len(pairs)-1} (by decide)\n  exact empty_unsat v last\n\nend {ns}\n\n#print axioms {ns}.no_assignment\n"
    Path(f"Check{n}.lean").write_text(p)
    print(n,count,len(pairs),len(parents),len(text.encode()),len(p.encode()))


if __name__=='__main__':main()
