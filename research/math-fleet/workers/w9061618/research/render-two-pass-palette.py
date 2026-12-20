"""Render the full 8931-model palette as one importable or flattenable Lean module."""
from pathlib import Path
import sys

def balanced(names):
    if len(names)==1:
        return names[0]
    h=len(names)//2
    return "("+balanced(names[:h])+" ++ "+balanced(names[h:])+")"

def append_proof(lemmas):
    if len(lemmas)==1: return lemmas[0]
    h=len(lemmas)//2
    return "(append "+append_proof(lemmas[:h])+" "+append_proof(lemmas[h:])+")"

def render(folder):
    output=["import E19GreedyFrontCatalog", "", "namespace E19OriginalHardPalette",
            "open E19GreedyFrontCatalog"]
    num=0
    for rank in range(6,12):
        defs,lemmas=[],[]
        for line in (folder / f"rank-{rank}.hex").read_text(encoding="ascii").splitlines():
            count,word=line.split()
            name="page"+str(num)
            verified="valid"+str(num)
            output += ["",f"def {name} := decode {rank} {count} 0x{word} []",
                       "set_option maxRecDepth 120000 in","set_option maxHeartbeats 0 in",
                       f"theorem {verified} : Verified {name} := of_all (by decide +kernel)"]
            defs.append(name); lemmas.append(verified); num+=1
        output += ["",f"def rank{rank} := "+balanced(defs),
                   f"theorem verify{rank} : Verified rank{rank} := "+append_proof(lemmas)]
    if num!=560: raise ValueError(num)
    output+=["","def bank (k : Nat) : List (List Nat) :="]
    for rank in range(6,12): output.append(f"  if k = {rank} then rank{rank} else")
    output+=["  []","","theorem verified (k : Nat) : Verified (bank k) := by","  unfold bank"]
    prefix="  "
    for rank in range(6,12):
        output += [prefix+"split",prefix+"· exact verify"+str(rank)]
        prefix += "  "
        if rank<11: output.append(prefix[:-2]+"·")
    output += [prefix[:-2]+"· intro row member",prefix+"cases member", "",
               "theorem covered (k : Nat) : ∀ r ∈ bank k, E19PaletteDecision.Covered r :=",
               "  E19GreedyFrontCatalog.covered (verified k)","","end E19OriginalHardPalette",
               "#print axioms E19OriginalHardPalette.verified","#print axioms E19OriginalHardPalette.covered"]
    return "\n".join(output)+"\n"

if __name__=="__main__":
    Path(sys.argv[2]).write_bytes(render(Path(sys.argv[1])).encode("utf-8"))
