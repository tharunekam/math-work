"""Generate the divisor checks for all 47 rows of the extremal input's lower square interval."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("receipt",type=Path)
parser.add_argument("out",type=Path)
args = parser.parse_args()
record=json.loads(args.receipt.read_bytes())["attainers"][0]
m,n,best=record["root"],record["target"],record["largest_prime_below"]
top=m*m
fib=[0,1]
while fib[-1]<=n:
    fib.append(fib[-1]+fib[-2])
rows=next(i for i,v in enumerate(fib) if n-best<v)
cols=next(i for i,v in enumerate(fib) if n-best<v*v)
factors=dict(record["shift_and_proper_factor"])
def save(name,imports,body):
    head="module\nprelude\n"+"".join("public import "+dep+"\n" for dep in imports)
    options="set_option maxRecDepth 24000\nset_option maxHeartbeats 18000000\n"
    (args.out/(name+".lean")).write_text(head+"@[expose] public section\nnamespace SunA154258.BelowDistance\nopen FiniteUpper BoundedPrimeWindow MenuDictionary\n"+options+body+"\nend SunA154258.BelowDistance\n")
def cases(lo,hi,pad):
    if hi==lo+1:
        return [pad+f"have eq : i.val={lo} := by omega",pad+"rw [eq]",pad+f"exact row_{lo} j"]
    k=(lo+hi)//2
    return [pad+f"by_cases at_{k} : i.val<{k}",pad+"·"]+cases(lo,k,pad+"  ")+[pad+"·"]+cases(k,hi,pad+"  ")
imports=[]
for i in range(rows):
    name=f"SunBelowDistanceRow{i:02d}"
    imports.append(name)
    table="#["+", ".join(str(factors.get(fib[i]+fib[j]**2,0)) for j in range(cols))+"]"
    save(name,["SunAllMenuFibonacci","BoundedPrimeWindow"],f"""
private def ds{i} : Array Nat := {table}
private theorem fast_{i} : ∀ j : Fin {cols},
    cell {n} {best} {top} {i} j.val (lookup {i}) (lookup j.val) (ds{i}[j.val]?.getD 0) = true := by
  decide +kernel

theorem row_{i} (j : Fin {cols}) : ∃ d, cell {n} {best} {top} {i} j.val (value {i}) (value j.val) d=true := by
  refine ⟨ds{i}[j.val]?.getD 0, ?_⟩
  rw [← fibonacci_value {i} (by decide), ← fibonacci_value j.val (by have h:=j.isLt; omega)]
  exact fast_{i} j
""")
save("SunBelowDistanceUpper",imports,f"""
theorem below_upper (p i j : Nat) (hi : 1<i) (hj : 1<j) (odd : p%2=1)
    (prime : PrimeSquareGap.Prime p) (par : value i%2=1 ∨ value j%2=1)
    (sum : p+value i+(value j)^2={n}) (below : p<{top}) : p≤{best} := by
  apply from_cells {n} {best} {top} {rows} {cols} (by decide +kernel) (by decide +kernel) _
    p i j hi hj odd prime par sum below
  intro i j
  have top:=i.isLt
"""+"\n".join(cases(0,rows,"  "))+"\n#print axioms below_upper\n")
