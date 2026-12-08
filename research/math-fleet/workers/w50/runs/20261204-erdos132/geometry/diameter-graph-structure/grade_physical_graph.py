"""Grade the golden-ratio and square-root-two diameter graph classifications."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def git(path,*args):
    return subprocess.check_output(["git","-C",path,*args])


def main():
    src=Path(__file__).resolve().parent
    formal=Path(sys.argv[1]).resolve()
    parent=Path(sys.argv[2]).resolve()
    build=parent/"build"
    receipt=parent/"receipt"
    build.mkdir(parents=True,exist_ok=True)
    receipt.mkdir(parents=True,exist_ok=True)
    names={"PlanarGram":"c325bd25c4885c1a89353f405b9630ff71045c8f",
           "DiameterGoldenPhysical":"9103b2b7abe5179a6d0ff92986e71c137fcf2e63",
           "DiameterGraphStructure":"a5f87de1f8f6cb40083d3b56c5ab1fdd9464d1c4",
           "DiameterPhysicalGraph":"d7bb569a93ea2d7e9aa3892176316a99eb08dca6",
           "RootTwoGraph":"4375dcf4cad923e29d959ff8a39436794af39422",
           "RootTwoPhysical":"37e0c69e74f9c1e5563cede9fb7e0f1d331bd2c1",
           "FourDiskDiameter":"bedd6f6eb893f942804c3da4f872834bfe3c385c",
           "FourDiskMatching":"8b0d84228b347b638364ee24eabe4f97c19aa545",
           "ThirteenRankGaps":"60de5b7307610be53e68794e2935d6eab7a64b9a",
           "FourDiskEquality":"1e7fe00c5e435dcc7dd976c2393dc1658a3a485f",
           "SmallProjectionGrid":"5ab840d51c16e594dcf9c77b3a256e550cc9ec3e",
           "DiameterRingIncidence":"988908fc30ea58ff9231d667ec440494a05ed743",
           "PolygonPaletteWitness":"7f120dc768f546b2108299f8b758526f47dba2b0"}
    expected={}
    for name,wanted in names.items():
        file=name+".lean"
        source_dir={"PlanarGram":src.parent.parent/"finite",
                    "DiameterGoldenPhysical":src.parent/"diameter-gap-star",
                    "ThirteenRankGaps":src.parent,
                    "SmallProjectionGrid":src.parent,
                    "DiameterRingIncidence":src.parent/"diameter-gap-star"}.get(name,src)
        data=git(source_dir,"show","HEAD:./"+file)
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==wanted
        text=data.decode()
        assert not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b",text)
        expected[name]=re.findall(r"^#print axioms (\S+)$",text,re.M)
        if name=="ThirteenRankGaps":
            assert expected[name]==["positive_chart","larger_angle_and_radius"]
            expected[name]=["Erdos132.ThirteenRankGaps."+item for item in expected[name]]
        (build/file).write_bytes(data)
    assert [len(v) for v in expected.values()]==[3,5,2,4,6,2,4,2,2,3,1,5,8]
    (receipt/"source.txt").write_bytes(git(src,"rev-parse","HEAD"))
    if "--sources-only" in sys.argv:
        print("Authenticated forty-seven declarations for diameter geometry, matching, frequent projections and the thirteen-site rank gaps.")
        return
    revision=git(formal,"rev-parse","HEAD").decode().strip()
    assert revision=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert git(formal/".lake/packages/mathlib","rev-parse","HEAD").decode().strip()=="0df444a360eaa60ab8c11dca51a86af692955474"
    (receipt/"formal-project.txt").write_text(revision+"\n")
    checks=src.parent.parent/"checks"
    paths=[build,formal/".lake/build/lib/lean",*sorted((formal/".lake/packages").glob("*/.lake/build/lib/lean"))]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
    result=subprocess.run([sys.executable,str(checks/"grade-eleven-fields.py"),*names],cwd=build,env=env)
    result.check_returncode()
    records={}
    for name in names:
        row=json.loads((receipt/(name+".json")).read_bytes())
        assert row["clean"] and row["exit_status"]==0 and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in row["lean"]
        actual=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",row["stdout"],re.M)
        assert actual==expected[name]
        files={}
        for suffix in (".olean",".olean.private",".olean.server",".ir",".ir.sig"):
            obj=build/(name+suffix)
            if obj.is_file():
                files[obj.name]=hashlib.sha256(obj.read_bytes()).hexdigest()
                shutil.copyfile(obj,receipt/obj.name)
        records[name]={"source_blob":names[name],"declarations":actual,"objects":files}
    (receipt/"diameter-graph-objects.json").write_text(json.dumps(records,indent=2)+"\n")


if __name__=="__main__":
    main()
