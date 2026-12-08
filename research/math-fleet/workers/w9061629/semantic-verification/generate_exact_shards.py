"""Expand the immutable full H2 candidate to genuine independently checkable Lean modules.

Run in an empty output directory and import these modules from the exact upstream
Lean project with all six original reductions already built. Compiling a shard
confirms only its own A/B-tested interval. E107All imports every shard before
applying the original mathematical bridge. No generated theorem assumes a guard.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
import json

EXPECTED = "6db022f48550741c16b145526c2b0fbfd37cc6edebc65a6498e50d41c7457f84"
HERE = Path(__file__).resolve().parent
parser = ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("out", type=Path)
parser.add_argument("--width", type=int, default=5)
args = parser.parse_args()
if not 1 <= args.width <= 990:
    parser.error("width must be in [1, 990]")
source = args.source.read_bytes()
if sha256(source).hexdigest() != EXPECTED:
    parser.error("source must be the exact corrected submission blob")
args.out.mkdir(parents=True, exist_ok=True)
if any(args.out.iterdir()):
    parser.error("the output directory must be empty")
text = source.decode()
before, sep, after = text.partition("set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n"
                                    "private theorem every_case : ∀ i : Fin 990, complete i := by decide +kernel")
assert sep and after.startswith("\n\ntheorem result") and "theorem target_from_checks" in before
target = after.split("theorem OMA.solution : ",1)[1].split(" :=",1)[0]
assert target.startswith("OMA.R_Erdos107_") and target.endswith(".H2")
base = before + """def AuditedCase (i : Fin 990) : Prop := complete i

instance (i : Fin 990) : Decidable (AuditedCase i) := inferInstanceAs (Decidable (complete i))

end OMA.E107CompactProof
"""

def write(stem, contents):
    (args.out/(stem+".lean")).write_text(contents)

def balance(items):
    if len(items)==1:
        return items[0]
    split=len(items)//2
    return f"(E107Interval.merge {balance(items[:split])} {balance(items[split:])})"

write("E107ArchiveBase",base)
copyfile(HERE/"E107IntervalAssembly.lean",args.out/"E107IntervalAssembly.lean")
shards=[]
for first in range(0,990,args.width):
    end=min(first+args.width,990)
    stem=f"E107Cases{first:03}To{end-1:03}"
    rows=["import E107ArchiveBase","import E107IntervalAssembly","",
          "namespace E107IndependentChecks","open OMA.E107CompactProof",""]
    leaves=[]
    for idx in range(first,end):
        name=f"checked{idx}"
        fin=f"(⟨{idx},by decide⟩ : Fin 990)"
        rows+=["set_option maxRecDepth 131072 in","set_option maxHeartbeats 0 in",
               f"private theorem {name} : AuditedCase {fin} := by decide +kernel",""]
        leaves.append(f"(E107Interval.single {fin} {name})")
    term=f"cover{first}To{end}"
    rows += [f"theorem {term} : E107Interval.Covers AuditedCase {first} {end} :=",
             "  "+balance(leaves),"","end E107IndependentChecks","",
             "#print axioms E107IndependentChecks."+term,""]
    write(stem,"\n".join(rows))
    shards.append((stem,term))
rows=["import "+name for name,_ in shards]
rows += ["","open E107IndependentChecks OMA.E107CompactProof","",
         f"theorem OMA.solution : {target} :=",
         "  target_from_checks (E107Interval.full "+balance([n for _,n in shards])+")","",
         "#print axioms OMA.solution",""]
write("E107All","\n".join(rows))
manifest={"source_sha256":EXPECTED,"total_cases":990,"shard_width":args.width,
          "registered_target":target,"prerequisite_modules":["E107ArchiveBase","E107IntervalAssembly"],
          "shards":[s for s,_ in shards],"final_module":"E107All",
          "sha256":{p.name:sha256(p.read_bytes()).hexdigest() for p in sorted(args.out.glob("*.lean"))}}
(args.out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
