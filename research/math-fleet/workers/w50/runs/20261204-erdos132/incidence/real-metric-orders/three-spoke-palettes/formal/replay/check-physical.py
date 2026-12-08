"""Compile the selected W50 source closure against the pinned upstream project."""
import argparse
import json
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("--conditional", action="store_true")
parser.add_argument("--generated",type=Path,help="directory of checked-in-provider specialized fourth-frame modules")
parser.add_argument("--shards", type=Path, help="original stock producer artifact directories for the nine finite row modules")
parser.add_argument("--root", dest="targets", action="append", required=True)
args = parser.parse_args()
if args.conditional and args.shards:
    parser.error("conditional declarations and production shards cannot be combined")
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
if args.generated:
    for file in sorted(args.generated.glob("ThreeSpokeLong*.lean")):
        if file.stem in sources:
            raise RuntimeError("generated module collides with a manually maintained module: "+file.stem)
        sources[file.stem]=file
sources[osm]=canonical
sources["AllDiameter"]=old/"diameter/AllDiameter.lean"
shards={}
if args.shards:
    for shape in range(3):
        folder=args.shards / f"two-gap-producer-{shape}"
        checksum=folder/"source-sha256.txt"
        sums={line.split()[1]:line.split()[0] for line in checksum.read_text().splitlines()}
        visited=set()
        def verify_inputs(name):
            if name in visited:
                return
            visited.add(name)
            file=sources[name]
            raw=file.read_bytes()
            if name=="PlanarGram":
                if file!=(initial/"finite/PlanarGram.lean"):
                    raise RuntimeError("wrong pinned PlanarGram provider")
            elif sums.get(name+".lean")!=hashlib.sha256(raw).hexdigest():
                raise RuntimeError("producer source differs from current proof input: "+name)
            for dep in re.findall(r"(?m)^(?:public )?import\s+([\w.]+)",raw.decode()):
                if dep in sources:
                    verify_inputs(dep)
        for band in range(3):
            name=f"ThreeSpokeBatch{shape}{band}"
            verify_inputs(name)
            archive=folder/(name+".olean")
            rawlog=folder/(name+".log")
            if not archive.is_file() or not rawlog.is_file():
                raise RuntimeError("missing producer object or stdout: "+name)
            report=rawlog.read_text()
            if "error:" in report or "sorryAx" in report:
                raise RuntimeError("invalid producer transcript: "+name)
            # The finite rows themselves have #print axioms entries.
            if "algebra_"+str(shape)+"_" not in report or "positive_"+str(shape)+"_" not in report:
                raise RuntimeError("both row-predicate families must be present: "+name)
            shutil.copyfile(rawlog,logdir/(name+".producer.log"))
            shards[name]=archive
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
    if name in shards:
        obj=shards[name]
        compiled=local.with_suffix(".olean")
        shutil.copyfile(obj,compiled)
        print("REUSED quantified row module",name,"olean sha256",digest(compiled.read_bytes()),flush=True)
        stack.remove(name)
        done.add(name)
        return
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
    transcript=log.read_text()
    if code or any(marker in transcript for marker in ("warning:","error:","sorryAx")):
        raise SystemExit(code or 1)
    stack.remove(name);done.add(name)
for target in args.targets:
    build(target)
if args.shards:
    if not set(shards)<=done:
        raise RuntimeError("the terminal did not use all nine source-verified row providers")
    targets={
        "ThreeSpokeTwoRare":"Erdos132.ThreeSpokeBatch.two_rare_of_four_cell",
        "ThreeSpokeRichCell":"Erdos132.ThreeSpokeBatch.two_rare_of_rich_four",
        "ThreeSpokeExactlyNine":"Erdos132.ThreeSpokeBatch.exact_nine",
        "ThreeSpokeFourLengths":"Erdos132.ThreeSpokeBatch.four_cross_of_local_bound",
        "ThreeSpokeNineNormalized":"Erdos132.ThreeSpokeSixSlots.normalized_nine_histogram",
        "ThreeSpokeNineRarity":"Erdos132.ThreeSpokeSixSlots.three_rare_of_histogram",
        "ThreeSpokeSharpNine":"Erdos132.ThreeSpokeSharpNine.witness",
        "ThreeSpokeSharpTwelve":"Erdos132.ThreeSpokeSharpTwelve.witness",
        "ThreeSpokeBinaryCell":"Erdos132.BinarySpokes.three_cross",
        "ThreeSpokeBinary":"Erdos132.BinarySpokes.card_le_four",
        "BinaryMatchingEight":"Erdos132.BinaryMatching.three_cross_of_eight",
        "ThreeSpokeBinaryExample":"Erdos132.BinarySpokeExample.witness",
    }
    if args.generated:
        targets["ThreeSpokeDiameterFree"]="Erdos132.ThreeSpokeDiameterFree.four_cross_distances"
        targets["ThreeSpokeLongExclusion"]="Erdos132.ThreeSpokeLongExclusion.no_unit_pair"
    for module in targets:
        if module not in done:
            raise RuntimeError("expected physical module missing: "+module)
    query=Path("ThreeSpokeAudit.lean")
    query.write_text("".join(f"import {m}\n" for m in targets)+"".join(f"#print axioms {t}\n" for t in targets.values()))
    command=["lean","-j1",str(query)]
    proc=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print("RUN",*command,flush=True)
    print(proc.stdout,end="",flush=True)
    (logdir/"endpoint-axioms.log").write_text(proc.stdout)
    if proc.returncode or "warning:" in proc.stdout or "error:" in proc.stdout:
        raise RuntimeError("endpoint audit failed")
    axioms={}
    for decl in targets.values():
        hit=re.search(r"'"+re.escape(decl)+r"' depends on axioms:\s*\[([^\]]*)\]",proc.stdout)
        if hit:
            found=set(re.findall(r"[A-Za-z_][\w.]*",hit.group(1)))
        elif "'"+decl+"' does not depend on any axioms" in proc.stdout:
            found=set()
        else:
            raise RuntimeError("missing endpoint axiom diagnostic: "+decl)
        if found-{"propext","Quot.sound","Classical.choice"}:
            raise RuntimeError("unexpected axiom at "+decl+": "+str(found))
        axioms[decl]=sorted(found)
    (logdir/"endpoint-receipt.json").write_text(json.dumps({
        "targets":axioms,"source_manifest":"sources.tsv",
        "producer":47949202028,"producer_sha":"503839f7e9f6e21c3e974ed40c065cb310a3411b",
        "lean":subprocess.check_output(["lean","--version"],text=True).strip(),
        "evidence":subprocess.check_output(["git","-C","../evidence","rev-parse","HEAD"],text=True).strip(),
        "audit_command":command,"exit_status":proc.returncode},indent=2)+"\n")
print("Compiled",len(done),"modules; explicitly conditional on row certificates:",args.conditional)
