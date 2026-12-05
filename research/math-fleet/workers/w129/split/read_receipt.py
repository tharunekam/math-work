"""Verify one matrix job's original artifact before counting any proof."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

def verify(archive, expected_digest, group):
    folder=Path(__file__).resolve().parent
    manifest=json.loads((folder/"ready/manifest.json").read_text())
    if sha256(archive.read_bytes()).hexdigest()!=expected_digest:
        raise ValueError("artifact digest mismatch")
    rows=manifest["reductions"] if group==0 else manifest["proofs"][2*(group-1):2*group]
    if not rows:
        raise ValueError("unknown group")
    with ZipFile(archive) as z:
        if z.testzip() is not None:raise ValueError("corrupt archive")
        def get(p):return z.read(p).decode().strip()
        if get("selected").splitlines()!=[r["path"] for r in rows]:raise ValueError("wrong file list")
        rev=get("revisions.txt").splitlines()
        if rev!=[manifest["canonical_base"],"9097e2f90e66d2f6244209cb1c07f7120d17ec53","0df444a360eaa60ab8c11dca51a86af692955474","3853caa01d8f5cfdee2718dd4302b3919ca1aeb7"]:raise ValueError("revision mismatch")
        version=get("lean-version.txt")
        assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
        results=[]
        for r in rows:
            p=r["path"];prefix=Path(p).stem+"/"
            assert get(prefix+"source.sha256").split()==[r["sha256"],"canonical/"+p]
            cmd=get(prefix+"command.txt");assert cmd=="bash /repo/tools/check.sh "+p+" /out/verdict.json"
            exit_code=int(get(prefix+"checker.exit"))
            if prefix+"verdict.json" in z.namelist():
                verdict=json.loads(get(prefix+"verdict.json"))
                assert verdict["file"]==p
                good=exit_code==0 and verdict["ok"] and verdict["verdict"]=="accepted" and "axioms within propext, Classical.choice, Quot.sound" in verdict["reason"]
                results.append(dict(path=p,sha256=r["sha256"],command=cmd,exit_code=exit_code,accepted=good,verdict=verdict["verdict"],reason=verdict["reason"]))
            else:
                results.append(dict(path=p,sha256=r["sha256"],command=cmd,exit_code=exit_code,accepted=False,verdict="missing"))
        return dict(group=group,run_id=47500521802,source_commit=rev[-1],canonical=rev[0],lean_version=version,archive_sha256=expected_digest,all_accepted=all(r["accepted"] for r in results),files=results)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('group',type=int);p.add_argument('archive',type=Path);p.add_argument('digest');a=p.parse_args()
    print(json.dumps(verify(a.archive,a.digest,a.group),indent=2))
