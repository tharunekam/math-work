"""Bind the 630 star cubes to the exact previously verified algebraic bank and planar geometry."""
import hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check_compiled_sources import compile_files

BASE="6e8fa2541f4853486857130c5bc82f5bd4694909"
PREFIX=Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates")
PHYSICAL={"w50-early-six-objects","six-index-deps","six-index-final"}|{"six-index-shard-"+str(i) for i in range(8)}
SOURCES={"StarMatchedIndex.lean":"a2a3658dc99e17187ee80c9890be8f0e002c62e3c43e77d6168dcd9c0e0b73d2","StarDecision.lean":"84e00055290c0a9b343ba33835ccf262455c91ea41280302e99d39d076ba4b51","StarQuota.lean":"0e21c7df46a0c119844368d6d6bdf467dbb7c9018f229a8950666d4359f44c5b","StarCube.lean":"1d7b3394228a1d4f0b32dbc4e9b7a4df2a7f5162c1b6b05c92f1b71bd9c5f2c4","SparseCircleRestriction.lean":"a099de50f569c08dd8caab76565132fd9224d17c83e97b69c52386fc61cb01ca","StarCubeGeometry.lean":"48fbbb912b0b72b86f22aa1a7fd7aa9d6a41092f9bcb42c7178a9c9379e2d5a0","StarForbiddenSeeds.lean":"8d19b1be9c3394691545fe29b56251cd4aa30610e89d4196a59c9e85a20bb9de"}

def write_final(source):
    roots=range(5507,5521)
    lines=["import StarMatchedIndex","import StarForbiddenSeeds"]
    for root in roots:
        lines.extend([f"import StarFull{root}",f"import StarWitness{root}"])
    lines += ["","namespace Erdos132.StarResolved","open Erdos132.StarDecision Erdos132.StarQuota",
              "open Erdos132.StarCube Erdos132.StarCubeGeometry Erdos132.PatternRestriction",
              "open Erdos132.StarGenerated",
              "def rootWord (i : Fin 14) : Nat := #["+
               ",".join(f"R{n}.rootWord" for n in roots)+"][i.val]!",
              "def mass (i : Fin 14) : Mass := #["+
               ",".join(f"R{n}.base" for n in roots)+"][i.val]!",
              "private theorem cases14 (i : Fin 14) : "+
               " ∨ ".join(f"i={j}" for j in range(14))+" := by decide +kernel",
              "theorem all_roots (i : Fin 14) (r : Row) (candidate : Candidate (mass i) r) :",
              "    ¬ Realizable (fullEdge (rootWord i) r) := by",
              "  rcases cases14 i with "+"|".join(["rfl"]*14)]
    for j,root in enumerate(roots):
        c="R"+str(root)
        lines += [f"  · change Candidate {c}.base r at candidate",
                  f"    change ¬ Realizable (fullEdge {c}.rootWord r)",
                  f"    obtain ⟨q, hits⟩ := matched_index {c}.bank r ({c}.covered r candidate)",
                  f"    exact excludes source_obstructions {c}.rootWord {c}.bank[q.val] r",
                  f"      {c}.evidence[q.val]! ({c}.valid q) hits"]
    lines+=["end Erdos132.StarResolved","#print axioms Erdos132.StarResolved.all_roots",""]
    (source/"StarPhysicalConclusion.lean").write_text("\n".join(lines),encoding="utf-8")

def main():
    workspace=Path(os.environ["GITHUB_WORKSPACE"])
    work=Path(os.environ["RUNNER_TEMP"])/"retained-stage-providers"
    work.mkdir()
    root=workspace/"evidence"
    assert subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()==BASE
    path=root/PREFIX
    sys.path.insert(0,str(path))
    from assemble_nine_ten import restore
    spec=json.loads((path/"nine-ten-checked-release.json").read_bytes())
    banks={one["name"]:one for one in spec["artifacts"] if one["name"] in PHYSICAL}
    assert set(banks)==PHYSICAL
    with TemporaryDirectory(dir=work) as tmp:
        physical=[restore(banks[k],work/k,Path(tmp)) for k in sorted(banks)]
    inventory={}
    for folder in physical:
        for src in folder.rglob("*.lean"):
            name=src.relative_to(folder).as_posix()
            actual=hashlib.sha256(src.read_bytes()).hexdigest()
            assert inventory.get(name,actual)==actual
            inventory[name]=actual
    original=json.loads((path/"indexed-six-source-hashes.json").read_bytes())
    assert original["patterns"]==4835 and len(original["source_sha256"])==617
    assert all(inventory.get(n)==h for n,h in original["source_sha256"].items())
    driver=Path(__file__).resolve().parent
    source=work/"sources"; source.mkdir()
    packet=driver/"five-colour"
    star=packet/"sparse-star"
    for module in SOURCES:
        folder=packet/"sparse-nine-ablation" if module=="SparseCircleRestriction.lean" else star
        shutil.copyfile(folder/module,source/module)
    prior=[Path(q).resolve() for q in os.environ["LEAN_PATH"].split(os.pathsep) if q]
    output=workspace/"star-geometry-verdict"
    core=["StarDecision","StarQuota","StarMatchedIndex","StarCube","SparseCircleRestriction","StarCubeGeometry","StarForbiddenSeeds"]
    compile_files(shutil.which("lean"),source,[*physical,*prior],output,SOURCES,core)
    results={v:json.loads((output/(v+".checked.json")).read_bytes()) for v in core}
    data=work/"data"
    subprocess.run(["node",str(star/"replay_star_nine.mjs"),str(path/"models.tsv"),str(data)],check=True)
    sys.path.insert(0,str(star))
    from grade_star import emit_root, DIGESTS
    from emit_star_witnesses import make, witness_modules
    for name,expected in DIGESTS.items():assert hashlib.sha256((data/name).read_bytes()).hexdigest()==expected
    archive={"cubes":json.loads((data/"obstruction-cubes.json").read_text()),
             "dags":json.loads((data/"quota-dag.json").read_text())}
    make(data/"obstruction-cubes.json",path/"models.tsv",source)
    targets=[]
    for line in (path/"models.tsv").read_text().splitlines():
        i,status,n,w=line.split()
        if status!="K" or n!="8":continue
        weights=[w.count(str(c)) for c in range(5)]
        numerical=emit_root(archive,source,int(i),weights)
        count=next((len(r["selected"]) for r in archive["cubes"] if r["id"]==int(i)),0)
        targets.extend(numerical+witness_modules(int(i),count))
    write_final(source)
    targets.append("StarPhysicalConclusion")
    full={name+".lean":hashlib.sha256((source/(name+".lean")).read_bytes()).hexdigest() for name in targets}
    compile_files(shutil.which("lean"),source,[*physical,*prior],output,full,targets)
    for n in core+targets:shutil.copyfile(source/(n+".lean"),output/(n+".lean"))
    (output/"aggregate.json").write_text(json.dumps({"pinned":SOURCES,"geometry":results,"generated":full,"physical_proofs":630,"star_roots":14,"endpoint":"Erdos132.StarResolved.all_roots","exit":0},indent=2)+"\n")
if __name__=="__main__":main()
