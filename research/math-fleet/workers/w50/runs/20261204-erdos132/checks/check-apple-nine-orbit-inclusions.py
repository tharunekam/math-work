"""Rebuild the 1,129 original Mathlib cut terms and certify their 86 ten-core orbits."""
import concurrent.futures
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

workspace = Path(os.environ["GITHUB_WORKSPACE"])
run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
fleet = workspace / "fleet" / run
source = workspace / "evidence" / run
stage = Path.cwd()
if sys.argv[1] == "cache":
    subprocess.run(["lake", "exe", "cache", "get", "Mathlib.Data.Finset.Prod", "Mathlib.Data.Fintype.Fin"], check=True)
    actual = subprocess.check_output(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
    if actual != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("Wrong Mathlib " + actual)
    sys.exit(0)

results = workspace / "nine-orbit-results"
results.mkdir()
os.environ["LEAN_PATH"] = str(stage) + os.pathsep + os.environ.get("LEAN_PATH", "")
subprocess.run(["lean", "--version"], check=True)

def read(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def packed(s, bits):
    data = [int(v,16) for v in s]
    if bits == 3:
        data += list(range(len(data),8))
    if sorted(data) != list(range(len(data))):
        raise ValueError("Invalid permutation")
    inverse = [0]*len(data)
    for i,j in enumerate(data):
        inverse[j] = i
    return tuple(sum(v << (bits*i) for i,v in enumerate(vals)) for vals in [data,inverse])

def emit(name, rows):
    (stage/(name+".lean")).write_bytes(("\n".join(rows)+"\n").encode("utf-8"))

def grade(module):
    path=stage/(module+".lean")
    command=["lean","-j1","-o", module+".olean", module+".lean"]
    result=subprocess.run(command,cwd=stage,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw=result.stdout.replace(b"\r\n",b"\n")
    log=results/(module+".log")
    log.write_bytes(raw)
    print("+ "+" ".join(command)+"\n"+hashlib.sha256(path.read_bytes()).hexdigest()+"  "+path.name+
          "\n"+raw.decode("utf-8", errors="replace")+"exit="+str(result.returncode),flush=True)
    result.check_returncode()
    subprocess.run([sys.executable,str(fleet/"checks/audit_lean_log.py"),str(path),str(log)],check=True)

cut_table=fleet/"receipts/thirteen-nine-explicit-ten-cores.tsv"
cuts=read(cut_table)
maps=read(source/"receipts/thirteen-word-orbits/nine-core-to-ten-core.tsv")
assert len(cuts)==len(maps)==1129
subprocess.run([sys.executable,str(fleet/"checks/emit_thirteen_cuts.py"),str(cut_table),str(stage)],check=True)
receipt=json.loads((fleet/"receipts/all-1129-cuts-252-profiles.json").read_text())
originals=(stage/"blocks.txt").read_text().splitlines()
assert len(originals)==48
for n in originals+["ThirteenAllCuts"]:
    file = stage/(n+".lean")
    canonical = file.read_bytes().replace(b"\r\n", b"\n")
    digest = hashlib.sha256(canonical).hexdigest()
    if receipt["modules"][n]["sha256"] != digest:
        raise ValueError("Generated cut terms changed: "+n)
    file.write_bytes(canonical)
for root in ["ThirteenWordOrbitCore","ThirteenOrbitRepresentatives","ThirteenNineOrbit"]:
    shutil.copyfile(source/"finite"/(root+".lean"),stage/(root+".lean"))
    grade(root)
shutil.copyfile(fleet/"finite/ThirteenCutCore.lean",stage/"ThirteenCutCore.lean")
grade("ThirteenCutCore")
names=[]
for b,original in enumerate(originals):
    name=f"NineOrbitBlock{b:02d}"
    names.append(name)
    subset=maps[24*b:24*b+24]
    lines=["import "+original,"import ThirteenNineOrbit","namespace Erdos132.ThirteenNineOrbit",
           "namespace "+name,"open Erdos132.ThirteenWordOrbit","open Erdos132.ThirteenCuts",
           "set_option maxRecDepth 30000","set_option maxHeartbeats 8000000"]
    for j,m in enumerate(subset):
        idx=24*b+j
        assert int(m["cut_index"])==idx
        i=int(m["ten_core_orbit"])
        word=cuts[idx]["word_base8_le"]
        sf,si=packed(m["from_representative_sites"],4)
        cf,ci=packed(m["from_representative_colours"],3)
        lines += [f"private theorem row{j} : Included {word} := by",
                  f"  refine ⟨{i}, by decide, ⟨{sf},{si},{cf},{ci}⟩, ?_⟩",
                  f"  rw [lookup{i}] <;> decide"]
    lines += [f"theorem included {{q : Cut}} (mem : q ∈ {original}.entries) : Included q.word := by",
              f"  simp only [{original}.entries,List.mem_cons,List.not_mem_nil,or_false] at mem",
              "  rcases mem with "+"|".join("rfl" for m in subset)]
    lines += [f"  · exact row{j}" for j in range(len(subset))]
    lines += ["end "+name,"end Erdos132.ThirteenNineOrbit","#print axioms Erdos132.ThirteenNineOrbit."+name+".included"]
    emit(name,lines)

lines=["import ThirteenAllCuts"]+["import "+n for n in names]+[
    "namespace Erdos132.ThirteenNineOrbit","open Erdos132.ThirteenCuts","set_option maxRecDepth 30000",
    "theorem all_cuts {q : Cut} (mem : ∃ block ∈ allInputs, q ∈ block) : Included q.word := by",
    "  obtain ⟨block,listed,inside⟩ := mem",
    "  simp only [allInputs,List.mem_cons,List.not_mem_nil,or_false] at listed",
    "  rcases listed with "+"|".join("rfl" for n in names)]
lines += ["  · exact "+n+".included inside" for n in names]
lines += ["end Erdos132.ThirteenNineOrbit","#print axioms Erdos132.ThirteenNineOrbit.all_cuts"]
emit("ThirteenAllNineOrbits",lines)
def pair(b):
    grade(originals[b])
    grade(names[b])
pair(0)
with concurrent.futures.ThreadPoolExecutor(max_workers=min(os.cpu_count() or 1,4)) as pool:
    list(pool.map(pair,range(1,48)))
grade("ThirteenAllCuts")
grade("ThirteenAllNineOrbits")
for module in ["ThirteenWordOrbitCore","ThirteenOrbitRepresentatives","ThirteenNineOrbit","ThirteenCutCore",
               *originals, *names, "ThirteenAllCuts","ThirteenAllNineOrbits"]:
    for ext in [".lean",".olean"]:
        shutil.copyfile(stage/(module+ext),results/(module+ext))
files=sorted(results.iterdir())
(results/"SHA256SUMS").write_bytes("".join(hashlib.sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n"
                                           for f in files).encode("ascii"))
print("Complete: all 1129 original cut rows belong to 86 named representatives.", flush=True)
