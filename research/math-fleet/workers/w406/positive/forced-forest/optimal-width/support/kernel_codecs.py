"""Generate compact kernel obligations for all original prime-47 support-to-scale pairs."""
from pathlib import Path
import hashlib
import re
import math

here=Path(__file__).resolve().parent
source_path=here.parent/'full-lifted/Isolated.lean'
if not source_path.exists():
    [source_path]=(here.parents[2]/'compact-release/isolated-ranked/proofs').glob('*.lean')
source=source_path.read_text()
assert hashlib.sha256(source.encode()).hexdigest()=="5f3dc0034212049690fc77bd1260ac30e35c9ddeb4c794a9bb46e3964567e05f"
fs=list(map(int,re.findall(r"private def factors : Array ℕ := #\[([\d,]+)\]",source)[-1].split(",")))
def unpack(n):
    shift=0
    acc=0
    while True:
        n,b=divmod(n,256)
        acc+=(b%128)*(2**shift)
        if b<128:
            return acc,n
        shift+=7

cases=[]
for name,code in re.findall(r"(?m)^def a(\d+) := [CM] (0x[0-9a-f]+) ",source):
    n=int(code,16)
    level,n=unpack(n)
    c,n=unpack(n)
    e,n=unpack(n)
    size,n=unpack(n)
    chosen=[]
    for _ in range(size):
        i,n=unpack(n)
        chosen.append(fs[i])
    assert int(name)==len(cases) and len(chosen)==len(set(chosen))
    cases.append((c,e,math.prod(chosen)))
assert len(cases)==2060
parts=["""import Init
namespace MathFleet.W406.SupportCodecs

private def rowOK (r : Nat × Nat × Nat) : Bool :=
  let s := 6*r.2.2
  let d := 2^((33*s/32).log2)
  let zero := decide (15*s ≤ 16*d)
  (r.1 == (if zero then 0 else 1)) &&
    ((2^r.2.1 : Nat) == (if zero then d else 2^((99*s/32).log2)))
"""]
names=[]
for j in range(0,len(cases),24):
    i=len(names)
    name=f"rows{i}"
    names.append(name)
    values=",".join(f"({c},{e},{n})" for c,e,n in cases[j:j+24])
    parts.append(f"private def {name} : List (Nat × Nat × Nat) := [{values}]\n")
    parts.append(f"private theorem checked{i} : {name}.all rowOK = true := by decide +kernel\n")
parts.append("private def blocks := ["+",".join(names)+"]\n")
parts.append("theorem all_original_scales : blocks.all (fun xs => xs.all rowOK) = true := by\n"
             "  simp only [blocks,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,"
             + ",".join(f"checked{i}" for i in range(len(names)))+"]\n")
parts.append("#print axioms all_original_scales\nend MathFleet.W406.SupportCodecs\n")
(here/"OriginalScales.lean").write_text("\n".join(parts))
