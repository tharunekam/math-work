"""Generate and combine small interval checks without normalizing 1,001 tests in one proof."""
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
builder = run_path(str(here / "generate-basis.py"))
header, finish = builder["header"], builder["finish"]
groups = builder["groups"]
source = header(["DivisorBasis"])
source += "def allDivisors : List Nat := " + str(builder["primes"]) + "\n\n"
source += "def hits (q : Nat) : Bool := decide (q<2) || allDivisors.any (fun d => decide (2≤d ∧ d∣q))\n\n"
source += """theorem join {f : Nat → Bool} {s m n : Nat}
    (left : (List.range' s m).all f=true) (right : (List.range' (s+m) n).all f=true) :
    (List.range' s (m+n)).all f=true := by
  rw [← List.range'_append]
  simp only [Nat.one_mul,List.all_append,left,right,Bool.true_and]

theorem combine {f : Nat → Bool} {l r : List Nat}
    (hl : l.all f=true) (hr : r.all f=true) : (l++r).all f=true := by
  rw [List.all_append,hl,hr]
  rfl
"""
finish("BasisSmall", source, "join")
source = header(["BasisSmall"] + [f"TrialGroup{i:02d}" for i in range(len(groups))])
def group_tree(lo,hi):
    if hi==lo+1:
        return (f"group{lo}",f"verified{lo}")
    mid=(lo+hi)//2
    ls,lp=group_tree(lo,mid)
    rs,rp=group_tree(mid,hi)
    return (f"({ls} ++ {rs})",f"(combine (f := geometricTest P 1000000) (l := {ls}) (r := {rs}) {lp} {rp})")
ls, proof = group_tree(0,len(groups))
source += "theorem tests : allDivisors.all (geometricTest P 1000000) = true := by\n"
source += f"  have link : allDivisors = {ls} := by rfl\n  rw [link]\n  exact {proof}\n"
finish("BasisAggregate", source, "tests")
chunks = [(i, min(32,1001-i)) for i in range(0,1001,32)]
for i, (start, length) in enumerate(chunks):
    source = header(["BasisSmall"])
    for label, fn in [("width","(widthTest 1000000)"),("hit","hits")]:
        source += f"theorem {label}{i} : (List.range' {start} {length}).all {fn} = true := by decide +kernel\n\n"
    finish(f"BasisRange{i:02d}", source, f"hit{i}")

def tree(label, lo, hi):
    if hi==lo+1:
        return label+str(lo)
    mid=(lo+hi)//2
    s=chunks[lo][0]
    m=chunks[mid][0]-s
    n=sum(l for _,l in chunks[mid:hi])
    return f"(join (s := {s}) (m := {m}) (n := {n}) {tree(label,lo,mid)} {tree(label,mid,hi)})"

source=header(["BasisAggregate"] + [f"BasisRange{i:02d}" for i in range(len(chunks))])
source += "theorem checked_factors : (List.range 1001).all (factorTest P 1000000) = true := by\n"
source += "  apply all_factors_of_basis _ _ _ allDivisors\n  · decide +kernel\n"
for label in ("width","hit"):
    source += "  · rw [List.range_eq_range']\n    exact "+tree(label,0,len(chunks))+"\n"
source += "  · exact tests\n"
finish("TrialMillion", source, "checked_factors")
