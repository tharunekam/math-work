"""Generate and combine small interval checks without normalizing 1,001 tests in one proof."""
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
builder = run_path(str(here / "generate-basis.py"))
header, finish = builder["header"], builder["finish"]
groups = builder["groups"]
source = header([f"TrialGroup{i:02d}" for i in range(len(groups))])
source += "def allDivisors : List Nat := " + " ++ ".join(f"group{i}" for i in range(len(groups))) + "\n\n"
source += "def hits (q : Nat) : Bool := decide (q<2) || allDivisors.any (fun d => decide (2≤d ∧ d∣q))\n\n"
source += """theorem join {f : Nat → Bool} {s m n : Nat}
    (left : (List.range' s m).all f=true) (right : (List.range' (s+m) n).all f=true) :
    (List.range' s (m+n)).all f=true := by
  rw [← List.range'_append]
  simpa only [Nat.one_mul,List.all_append,left,right,Bool.true_and]

"""
source += "theorem tests : allDivisors.all (geometricTest P 1000000) = true := by\n"
source += "  simp only [allDivisors, List.all_append, " + ", ".join(f"verified{i}" for i in range(len(groups))) + ", Bool.true_and]\n"
finish("BasisTable", source, "tests")
chunks = [(i, min(32,1001-i)) for i in range(0,1001,32)]
for i, (start, length) in enumerate(chunks):
    source = header(["BasisTable"])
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

source=header([f"BasisRange{i:02d}" for i in range(len(chunks))])
source += "theorem checked_factors : (List.range 1001).all (factorTest P 1000000) = true := by\n"
source += "  apply all_factors_of_basis _ _ _ allDivisors\n  · decide +kernel\n"
for label in ("width","hit"):
    source += "  · rw [List.range_eq_range']\n    exact "+tree(label,0,len(chunks))+"\n"
source += "  · exact tests\n"
finish("TrialMillion", source, "checked_factors")
