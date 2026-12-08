"""Grade the complete affine regular polygon fixed-step count with the original W50 axiom auditor."""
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
    manifest=json.loads((src/"sources.json").read_bytes())
    names={row["name"]:row["blob"] for row in manifest}
    if len(names)!=5 or sum(row["declarations"] for row in manifest)!=20:
        raise ValueError("expected five ordered modules with twenty explicit declarations")
    where={row["name"]:row["where"] for row in manifest}
    repo=Path(git(src,"rev-parse","--show-toplevel").decode().strip())
    expected={}
    for name,wanted in names.items():
        file=name+".lean"
        path=(src.parent/where[name]/file).relative_to(repo).as_posix()
        data=git(repo,"show","HEAD:"+path)
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==wanted
        text=data.decode()
        assert not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b",text)
        expected[name]=re.findall(r"^#print axioms (\S+)$",text,re.M)
        (build/file).write_bytes(data)
    assert [len(v) for v in expected.values()]==[row["declarations"] for row in manifest]
    (receipt/"source.txt").write_bytes(git(src,"rev-parse","HEAD"))
    if "--sources-only" in sys.argv:
        print("Authenticated five sources including the actual Euclidean chord formulas and cardinal bounds.")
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
    (receipt/"regular-step-objects.json").write_text(json.dumps(records,indent=2)+"\n")


if __name__=="__main__":
    main()
