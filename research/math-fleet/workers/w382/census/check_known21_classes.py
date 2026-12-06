"""Certify whole initial classes of the 21-point half using the original 10,015-word proof."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import zipfile

from accepted_capacities import restore_capacities
from forward_tables import render_tables
from native_project import configure

HERE=Path(__file__).resolve().parent
build, prior, exe = (Path(v).resolve() for v in sys.argv[1:4])
mode=sys.argv[4]
assert mode in ("pilot","all")
stock, compiler, restore = configure(build, prior, exe)
caps=restore_capacities(build,compiler)["capacities"]
original=subprocess.check_output(["gh","api",
    f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/15964623050/zip"])
assert hashlib.sha256(original).hexdigest()=="822e58236f859b6256ab92cc5be27139d33852ebdb3e425f3e3ba572848932e3"
with zipfile.ZipFile(io.BytesIO(original)) as archive:
    record=json.loads(archive.read("build/dual-domains-kernel.json"))
    assert record["compiler"]==compiler and record["exit_status"]==0
    assert record["worker"]=="b1d6cc80e45f3a5bc57c0129b40556702ed79f49"
    assert record["numeric"]["profiles"]==10015
    for name, expected in record["sources"].items():
        assert name==PurePosixPath(name).name and name.endswith(".lean")
        data=archive.read("build/"+name)
        assert hashlib.sha256(data).hexdigest()==expected
        dest=build/name
        if dest.exists():
            assert dest.read_bytes()==data,name
        else:
            dest.write_bytes(data)
        obj=dest.with_suffix(".olean")
        if "build/"+obj.name in archive.namelist() and not obj.exists():
            obj.write_bytes(archive.read("build/"+obj.name))
assert (build/"DualDomain21Catalogue.olean").is_file()
restore("PrefixCatalogue")
options=["set_option maxHeartbeats 0","set_option maxRecDepth 65536"]
ns="FourTermInterval.Known21"
def kernel(name,imports,lines):
    data=["import "+module for module in imports]+["","namespace "+ns,"open FourTermInterval.Extrema",
        "open FourTermInterval.Capped",*options,""]+lines+["end "+ns]
    (build/(name+".lean")).write_text("\n".join(data)+"\n",encoding="utf-8",newline="\n")
    stock.kernel(build,name)

imported="Erdos142Interval90.AdjacentHalves.DualDomain21Catalogue"
kernel("Known21Data",["PrefixCatalogue","ForwardCap44","DualDomain21Catalogue"],render_tables(45,caps)+[
    "theorem free_front {s : Nat → Bool} (h : Free s 90) : Free s 45 := by",
    "  intro a d p limit w x y z","  exact h a d p (by omega) w x y z"])
plan=json.loads((HERE/"known21-classes.json").read_bytes())
assert plan["class_count"]==460 and plan["covered_profiles"]==468
# The old catalogue groups words by their original rational certificates. Find
# the exact index for each selected word and let the kernel check that position.
pairs=[tuple(map(int,l.split())) for l in (HERE.parent/"forest/dual-domains-assignment.txt").read_text().splitlines()]
ordered=[w for w,k in sorted(pairs,key=lambda p:p[1])]
assert len(set(ordered))==len(ordered)==10015
indices={w:i for i,w in enumerate(ordered)}
cases=plan["cases"]
if mode=="pilot":
    cases=[min(cases,key=lambda r:r["nodes"]),min(cases,key=lambda r:r["depth"]),
           next(r for r in cases if len(r["words"])==2)]
assert len({(r["depth"],r["prefix"]) for r in cases})==len(cases)

def prove(row):
    depth,key,need,words=row["depth"],row["prefix"],row["needed"],row["words"]
    assert all(w%2**depth==key and w.bit_count()==21 for w in words)
    assert words==sorted(words) and 1<=len(words)<=2
    def tree(items):
        if not items:return ".empty"
        half=len(items)//2
        return f"(.node {tree(items[:half])} {items[half]} {tree(items[half+1:])})"
    stem=f"Known21D{depth}K{key:08}"
    lines=[f"namespace {stem}",f"def words : List Nat := {words}",
        "private def catalogue : ForwardCatalogue.MaskSet := "+tree(words),
        "private theorem aligned : catalogue.words = words := by decide +kernel",
        f"private theorem from_original (w : Nat) (member : w ∈ words) : w ∈ {imported}.catalogue := by",
        "  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at member",
        "  rcases member with "+" | ".join("rfl" for _ in words)]
    for w in words:
        assert ordered[indices[w]] == w
        lines += [f"  · exact (by decide +kernel : {w} ∈ {imported}.catalogue)"]
    lines += ["private theorem complete (s : Nat → Bool) (hf : Free s 45)",
        f"    (initial : mask s 0 {depth} = {key}) (size : count s 0 45 = 21) : mask s 0 45 ∈ words := by",
        "  rw [← aligned]",
        f"  apply PrefixCatalogue.covers (remaining := {45-depth}) (needed := {need})",
        "    ForwardCap44.all rows catalogue (by decide) (by decide +kernel) (by decide +kernel) ?_ hf initial size",
        "  rw [← funext fastCap_eq]",
        f"  have banned : PrefixCatalogue.bans rows {key} {depth} = {row['initial_banned']} := by decide +kernel",
        "  rw [banned]","  decide +kernel","",
        "theorem upper {s : Nat → Bool} (hf : Free s 90)",
        f"    (initial : mask s 0 {depth} = {key}) (size : count s 0 45 = 21) : count s 0 90 ≤ 40 :=",
        f"  {imported}.upper hf (from_original _ (complete s (free_front hf) initial size))",
        f"end {stem}"]
    kernel(stem,["Known21Data"],lines)
    return stem

with ThreadPoolExecutor(max_workers=2) as pool:
    modules=list(pool.map(prove,cases))
decls=[(m,ns+"."+m+".upper") for m in modules]
axioms={}
for pos in range(0,len(decls),32):
    axioms.update(stock.audit(build,f"AuditKnown21_{pos//32:03}",decls[pos:pos+32]))
rec={"worker":os.environ["GITHUB_SHA"],"compiler":compiler,"run":os.environ["GITHUB_RUN_ID"],"mode":mode,
     "original_10015_run":47584326231,"original_all_widths_run":47599167474,
     "classes":len(cases),"complete_words":sum(r["profiles"] for r in cases),
     "enumeration_nodes":sum(r["nodes"] for r in cases),"axioms":axioms,"exit_status":0}
(build/"known21.receipt.json").write_text(json.dumps(rec,indent=2)+"\n")
print(json.dumps({k:v for k,v in rec.items() if k!="axioms"}),flush=True)
