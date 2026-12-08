"""Check the W50 regular-polygon deletion proof on the pinned stock release.

The two checked sources use independent proofs of circle uniqueness. Either
implementation establishes the same theorem. Keep each complete transcript.
"""
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

project, work, receipts = map(lambda x: Path(x).resolve(), sys.argv[1:])
receipts.mkdir(parents=True, exist_ok=True)
packet = Path(__file__).resolve().parent
git = lambda cwd, *args: subprocess.check_output(["git", "-C", str(cwd), *args]).decode().strip()
formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib = "0df444a360eaa60ab8c11dca51a86af692955474"
assert git(project,"rev-parse","HEAD") == formal
assert git(project/".lake/packages/mathlib","rev-parse","HEAD")==mathlib
lean = subprocess.check_output(["lean", "--version"]).decode().strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean
record = {"lean":lean,"mathlib":mathlib,"formal_conjectures":formal,
          "worker_head":git(packet,"rev-parse","HEAD"),"attempts":{}}
approved = {"propext","Classical.choice","Quot.sound"}
targets = {"Erdos132.RegularDeletion.regular_sets_equal",
           "Erdos132.RegularDeletion.two_deletions_cannot_both_be_regular"}
for style, rel in [("sphere","RegularDeletion.lean"),("algebra","regular-complex-algebra/RegularDeletion.lean")]:
    directory=work/style
    directory.mkdir(parents=True,exist_ok=True)
    dst=directory/"RegularDeletion.lean"
    expected=git(packet,"rev-parse","HEAD:./"+rel)
    data=subprocess.check_output(["git","-C",str(packet),"cat-file","blob",expected])
    blob=sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert blob==expected,(rel,blob,expected)
    dst.write_bytes(data)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[directory,project/".lake/build/lib/lean",
         *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])))
    cmd=["lean","-j1","-s","65536","-o","RegularDeletion.olean","RegularDeletion.lean"]
    print(style, "+", *cmd, flush=True)
    p=subprocess.run(cmd,env=env,cwd=directory,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=p.stdout.decode("utf-8")
    print(log,flush=True)
    print("EXIT",p.returncode,style,flush=True)
    (receipts/(style+".log")).write_bytes(p.stdout)
    rec={"source":rel,"git_blob":blob,"source_sha256":sha256(data).hexdigest(),
         "exit_status":p.returncode,"command":cmd,"stdout_sha256":sha256(p.stdout).hexdigest()}
    record["attempts"][style]=rec
    if p.returncode==0:
        axes=dict(re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.M))
        assert set(axes)==targets,(style,axes)
        assert all({a.strip() for a in ax.split(",") if a.strip()}<=approved for ax in axes.values())
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",data.decode())
        assert "sorryAx" not in log
        rec["axioms"]=axes
        obj=directory/"RegularDeletion.olean"
        rec["olean_sha256"]=sha256(obj.read_bytes()).hexdigest()
        out=receipts/style
        out.mkdir(exist_ok=True)
        for f in directory.glob("RegularDeletion.*"):
            if f.is_file():shutil.copyfile(f,out/f.name)
    (receipts/"receipt.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
assert any(a['exit_status']==0 for a in record['attempts'].values()), "No proof checked"
