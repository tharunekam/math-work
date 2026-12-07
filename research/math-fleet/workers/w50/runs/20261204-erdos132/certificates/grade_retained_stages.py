"""Check the exact labelled retained-list statements for each size from four through nine."""
import hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory

from bind_two_ordered_archives import stage
from check_compiled_sources import compile_files

BASE="6e8fa2541f4853486857130c5bc82f5bd4694909"
PREFIX=Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates")
PHYSICAL={"w50-early-six-objects","six-index-deps","six-index-final"}|{"six-index-shard-"+str(i) for i in range(8)}
SOURCES={"FourFiveKeptBounds.lean":"a51f1fda7501adfadb45faf4a81d836664a8c2dd1edbb630849900538e893a5f","RetainedStages.lean":"69fa26512e57a6d43ec8276146e254756e2e0a42bae4ff850d0b00736d03ef8c"}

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
    ordered=json.loads((driver/"ordered-geometry-two-archives.json").read_bytes())
    packet=work/"ordered";packet.mkdir()
    objects,_=stage(ordered,packet,["CanonicalNineInterface.olean","CanonicalComplete.olean"])
    prior=[Path(q).resolve() for q in os.environ["LEAN_PATH"].split(os.pathsep) if q]
    output=workspace/"retained-stages-verdict"
    modules=["FourFiveKeptBounds","RetainedStages"]
    source=driver/"canonical-geometry"
    compile_files(shutil.which("lean"),source,[objects,*physical,*prior],output,SOURCES,modules)
    for module in modules:shutil.copyfile(source/(module+".lean"),output/(module+".lean"))
    final=json.loads((output/"RetainedStages.checked.json").read_bytes())
    for t in ["four","five","six","seven","eight","nine"]:
        assert "'Erdos132.Coverage.RetainedStages."+t+"' depends on axioms:" in final["stdout"]
    (output/"retained.json").write_text(json.dumps({"sources":SOURCES,"providers":banks,"ordered":ordered,"kernel":final,"exit":0},indent=2)+"\n")
if __name__=="__main__":main()
