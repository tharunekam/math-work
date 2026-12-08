"""Grade the reflected third-distance geometry on a saturated two-leaf star with the original W50 axiom auditor."""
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
           "TwoLeafTransfer":"962844bb5c9f59927f968ed387312d68cf57bbf3",
           "DiameterPathGeometry":"7e79e71cd0244505779d03db27c8edda2afa5692"}
    expected={}
    for name,wanted in names.items():
        file=name+".lean"
        source_dir=src.parent.parent/"finite" if name=="PlanarGram" else src
        data=git(source_dir,"show","HEAD:./"+file)
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==wanted
        text=data.decode()
        assert not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b",text)
        expected[name]=re.findall(r"^#print axioms (\S+)$",text,re.M)
        (build/file).write_bytes(data)
    assert [len(v) for v in expected.values()]==[3,4,4]
    (receipt/"source.txt").write_bytes(git(src,"rev-parse","HEAD"))
    if "--sources-only" in sys.argv:
        print("Authenticated eleven declarations for the two-leaf contacts, double-star strip, pentagon and triangle obstruction.")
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
    (receipt/"two-leaf-objects.json").write_text(json.dumps(records,indent=2)+"\n")


if __name__=="__main__":
    main()
