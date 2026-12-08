"""Materialize the two vetted offset-19 files without checking out the large upstream data tree."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

PARENT = "4a41e37694e2766865df49409d32f8bb5cb6ddd7"
BRANCH = "batch/w9061631-sierpinski-unbounded-offset19"
REMOTE = "https://github.com/tharunekam/open-math-agents.git"
EXPECTED_TREE = "500867c51011ae553b885b948fd51a71049e4146"
FILES = {
    "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.lean": "6787b04cd6c5e51e668b2577052d2fb98b05fd42",
    "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.H1.lean": "b172ef62b3ebb3c6a290cb39ebe15b357259837d",
}
EXPECTED_DIRS = {
    "proofs": "6e580dd2a0438b278bf09ababd90db72936efbe4",
    "reductions": "a28faf80bf3898730fe9ce5348607fb7515031e5",
}

def run(work, *args, data=None, env=None):
    return subprocess.run(["git","-C",str(work),*args],input=data,stdout=subprocess.PIPE,
                          check=True,env=env).stdout

def oid(work,*args,**kwargs):
    return run(work,*args,**kwargs).decode("ascii").strip()

def tree(work, old, updates):
    records = {}
    for entry in run(work,"ls-tree","-z",old).split(b"\0"):
        if entry:
            kind, name = entry.split(b"\t",1)
            records[name] = kind
    for name, value in updates.items():
        records[name.encode()] = value.encode()
    entries = b"".join(value+b"\t"+name+b"\0" for name,value in records.items())
    # mktree canonicalizes Git's directory-aware sort and preserves all other entries.
    return oid(work,"mktree","-z","--missing",data=entries)

def current(work):
    row=run(work,"ls-remote","--heads","origin","refs/heads/"+BRANCH).split()
    return row[0].decode() if row else None

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--push",action="store_true",help="Publish only the verified tree to the named user-fork ref.")
    parser.add_argument("--thin-pack",type=Path,help="Write the portable thin pack against the existing parent commit.")
    args=parser.parse_args()
    source=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="sierpinski-offset19-") as temp:
        work=Path(temp)
        run(work,"init","--bare","--quiet")
        run(work,"remote","add","origin",REMOTE)
        run(work,"config","remote.origin.promisor","true")
        run(work,"config","remote.origin.partialclonefilter","tree:0")
        run(work,"fetch","--quiet","--filter=tree:0","--no-tags","--depth=1","origin",PARENT)
        root=oid(work,"rev-parse",PARENT+"^{tree}")
        patched={}
        for path, expected in FILES.items():
            folder,name=path.split("/",1)
            blob=oid(work,"hash-object","-w","--stdin",data=(source/path).read_bytes())
            if blob!=expected:
                raise ValueError("Worker source changed: "+path)
            before=oid(work,"rev-parse",PARENT+":"+folder)
            after=tree(work,before,{name:"100644 blob "+blob})
            if after!=EXPECTED_DIRS[folder]:
                raise ValueError("Unexpected reconstructed "+folder+" Git tree")
            patched[folder]="040000 tree "+after
        fixed=tree(work,root,patched)
        if fixed!=EXPECTED_TREE:
            raise ValueError("The two-file root differs from the independently computed tree")
        existing=current(work)
        parent=PARENT
        if existing and existing!=PARENT:
            run(work,"fetch","--quiet","--filter=tree:0","--depth=3","--no-tags","origin",existing)
            if oid(work,"rev-parse",existing+"^{tree}")==fixed:
                print(json.dumps({"branch":BRANCH,"commit":existing,"tree":fixed,"state":"already materialized"}))
                return
            changed=set(run(work,"diff","--name-only",PARENT,existing).decode().splitlines())
            if not changed or not changed.issubset(FILES):
                raise ValueError("Named fork acquired unrelated changes")
            for path in changed:
                if oid(work,"rev-parse",existing+":"+path)!=FILES[path]:
                    raise ValueError("Named fork has a different original source for "+path)
            if subprocess.run(["git","-C",str(work),"merge-base","--is-ancestor",PARENT,existing]).returncode:
                raise ValueError("Named fork moved outside the registered dependency history")
            parent=existing
        env=dict(os.environ)
        for key in ("AUTHOR","COMMITTER"):
            env["GIT_"+key+"_NAME"]="Open Math Fleet"
            env["GIT_"+key+"_EMAIL"]="fleet@users.noreply.github.com"
            env["GIT_"+key+"_DATE"]="2026-12-08T18:14:27Z"
        msg=b"Prove the unbounded mixed-factor divisor witness at offset nineteen\n"
        commit=oid(work,"commit-tree",fixed,"-p",parent,data=msg,env=env)
        if args.thin_pack:
            args.thin_pack.write_bytes(run(work,"pack-objects","--stdout","--revs","--thin",
                                           data=(commit+"\n^"+PARENT+"\n").encode()))
        if args.push:
            # A normal fast-forward push preserves any competing history.
            run(work,"push","origin",commit+":refs/heads/"+BRANCH)
            if current(work)!=commit:
                raise RuntimeError("Named ref readback disagrees after push")
        print(json.dumps({"branch":BRANCH,"worker_parent":PARENT,"commit_parent":parent,"commit":commit,
                          "tree":fixed,"subtrees":EXPECTED_DIRS,"blobs":FILES,"pushed":args.push},sort_keys=True))

if __name__=="__main__":
    main()
