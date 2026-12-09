#!/usr/bin/env python3
"""Generate a small-import numeric proof from the grouped factorial certificates."""
import argparse
from pathlib import Path
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("generated",type=Path,help="directory produced with generate_factorial_lean.py --chunk-log 10")
parser.add_argument("output",type=Path)
parser.add_argument("--first",type=int,default=4,choices=range(30))
args=parser.parse_args()
src=args.generated;out=args.output;out.mkdir(exist_ok=True,parents=True)
number=re.search(r"def modulus : Nat := (\d+)",(src/"CatalogueFactorialNumbers.lean").read_text(encoding='utf-8')).group(1)
s="""prelude
import Init.Data.Nat.Basic
import Init.Data.List.Basic

namespace Erdos1052.Catalogue53791.Factorial.Fast

def modulus : Nat := NNN

def blockMod (N : Nat) : Nat → Nat → Nat
  | 0, a => (a+1) % N
  | k+1, a => (blockMod N k a * blockMod N k (a+2^k)) % N

def blocksMod (N a : Nat) : List Nat → Nat
  | [] => 1 % N
  | k::ks => (blockMod N k a * blocksMod N (a+2^k) ks) % N

def width : List Nat → Nat
  | [] => 0
  | k::ks => 2^k + width ks

def Rule (P : Nat → Nat → Prop) : Prop :=
  ∀ a b r s t : Nat, ∀ ks : List Nat, b = a + width ks → P a r →
    blocksMod modulus a ks = s → (r*s)%modulus = t → P b t

end Erdos1052.Catalogue53791.Factorial.Fast
""".replace("NNN",number)
(out/"CatalogueFactorialFast.lean").write_bytes(s.encode('utf-8'))
for i in range(args.first,30):
    s=(src/f"CatalogueFactorialInterval{i:02d}.lean").read_text(encoding='utf-8')
    if "private theorem advance_" not in s:
        raise ValueError("the focused construction requires grouped input (e.g. --chunk-log 10)")
    s=s.replace("import CatalogueFactorialBlocks\nimport CatalogueFactorialNumbers","prelude\nimport CatalogueFactorialFast")
    s=s.replace("Erdos1052.Catalogue53791.Factorial","Erdos1052.Catalogue53791.Factorial.Fast")
    s=re.sub(r"(theorem (?:advance_\d+_\d+|step_\d+)) \(h :",r"\1 {P : Nat → Nat → Prop} (rule : Rule P) (h :",s)
    s=re.sub(r"fac (\d+) % modulus = (\d+)",r"P \1 \2",s)
    s=re.sub(r"residue_step \(a := (\d+)\) \(b := (\d+)\) \(ks := \[(\d+)\]\) \(s := (part_\d+_\d+)\)",r"rule \1 \2 _ \4 _ [\3]",s)
    s=s.replace("(by decide +kernel)","(of_decide_eq_true rfl)")
    s=re.sub(r"\(advance_(\d+_\d+) ",r"(advance_\1 rule ",s)
    (out/f"CatalogueFactorialFastData{i:02d}.lean").write_bytes(s.encode('utf-8'))
lines = ["  have hbase : fac 0 % modulus = 1 := by decide +kernel"]
for i in range(30):
    previous = "hbase" if i == 0 else f"h{i-1:02d}"
    step = f"step_{i:02d}" if i < args.first else f"Fast.step_{i:02d} (P := fun a r => fac a % modulus = r) fast_rule"
    lines.append(f"  have h{i:02d} := {step} {previous}")
lines.append("  exact h29")
proof="\n".join(lines)
s="".join(f"import CatalogueFactorialInterval{i:02d}\n" for i in range(args.first))
s+="".join(f"import CatalogueFactorialFastData{i:02d}\n" for i in range(args.first,30))
s+="import CatalogueFactorialFastTransfer\n\nnamespace Erdos1052.Catalogue53791.Factorial\n\n"
s+="set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n"
s+="theorem factorial_residue : fac 974060 % modulus = residue := by\n"+proof+"\n\n#print axioms factorial_residue\n\nend Erdos1052.Catalogue53791.Factorial\n"
(out/"CatalogueFactorialValue.lean").write_bytes(s.encode('utf-8'))
