"""Compile the selected W50 source closure against the pinned upstream project."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("--conditional", action="store_true")
parser.add_argument("--root", dest="targets", action="append", required=True)
args = parser.parse_args()
run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
evidence = Path("../evidence") / run / "incidence/real-metric-orders"
old = Path("../diameter") / run
initial = Path("../geometric") / run
canonical = Path("../upstream/statements/erdos-132.lean")
provider = evidence / "three-spoke-palettes/formal"
logdir = Path("three-spoke-logs")
logdir.mkdir(exist_ok=True)
osm = "OMAStatements.S_erdos_132"
conditional_targets = {
    "ThreeSpokeEndpoint":"two_gap_classification", "ThreeSpokeRareBank":"subunit_cross_colour",
    "ThreeSpokeFourCell":"actual_four_cell", "ThreeSpokeDiameterCell":"actual_four_cell_diameter",
    "ThreeSpokeTwoRare":"two_rare_of_four_cell", "ThreeSpokeRichCell":"two_rare_of_rich_four",
    "ThreeSpokeExactlyNine":"exact_nine",
}
sources = {}
for base in [old, evidence]:
    for file in sorted(base.rglob("*.lean")):
        name=file.stem
        if name in sources and file.read_bytes()!=sources[name].read_bytes() and base==old:
            if file.parent.name=="diameter":
                sources[name]=file
            continue
        sources[name]=file
sources["PlanarGram"]=initial/"finite/PlanarGram.lean"
sources["ThirdGradeKernel"]=initial/"incidence/real-metric-orders/ThirdGradeKernel.lean"
sources["DiameterSeparation"]=old/"seven/DiameterSeparation.lean"
sources[osm]=canonical
sources["AllDiameter"]=old/"diameter/AllDiameter.lean"
stack=set()
done=set()
manifest=[]
def digest(data):
    return hashlib.sha256(data).hexdigest()
def build(name):
    if name in done:
        return
    if name in stack:
        raise RuntimeError("dependency cycle at "+name)
    stack.add(name)
    file=sources[name]
    raw=file.read_bytes()
    src=raw.decode()
    if args.conditional and name=="ThreeSpokeAll":
        src="""import ThreeSpokePalette
namespace Erdos132.ThreeSpokeBatch
open Erdos132.ThreeSpokeScreen Erdos132.ThreeSpokePositive
class RowCertificates : Prop where
  algebra : Complete
  signed : PositiveComplete
theorem all_algebraic [r : RowCertificates] : Complete := r.algebra
theorem all_positive [r : RowCertificates] : PositiveComplete := r.signed
end Erdos132.ThreeSpokeBatch
"""
    if args.conditional and name in conditional_targets:
        marker="theorem "+conditional_targets[name]+" "
        assert src.count(marker)==1, (file,marker)
        pos=src.index(marker)
        doc=src.rfind("/--",0,pos)
        if doc!=-1 and src.index("-/",doc)+2==len(src[:pos].rstrip()):
            pos=doc
        src=src[:pos]+"variable [rows : RowCertificates]\ninclude rows\n\n"+src[pos:]
    for dep in re.findall(r"(?m)^(?:public )?import\s+([\w.]+)",src):
        if dep in sources:
            build(dep)
    local=Path(*name.split(".")).with_suffix(".lean")
    local.parent.mkdir(parents=True,exist_ok=True)
    local.write_text(src,encoding="utf8")
    manifest.append((name,str(file),digest(raw),digest(src.encode())))
    (logdir/"sources.tsv").write_text("\n".join("\t".join(row) for row in manifest)+"\n")
    command=["lean","-j1","-o",str(local.with_suffix(".olean")),str(local)]
    print("RUN",*command,flush=True)
    log=logdir/(name+".log")
    with log.open("w",encoding="utf8") as out:
        proc=subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        for line in proc.stdout:
            print(line,end="",flush=True)
            out.write(line)
        code=proc.wait()
    print(name,"exit",code,flush=True)
    if code or "sorryAx" in log.read_text():
        raise SystemExit(code or 1)
    stack.remove(name);done.add(name)
for target in args.targets:
    build(target)
print("Compiled",len(done),"modules; explicitly conditional on row certificates:",args.conditional)
