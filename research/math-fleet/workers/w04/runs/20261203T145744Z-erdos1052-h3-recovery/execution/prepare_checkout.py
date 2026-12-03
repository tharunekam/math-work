"""Prepare an attributed one-file commit on the pinned canonical base, without running Lean."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess

root = Path(__file__).resolve().parent
work = root.parent
dest = root / "checkout"
base = "b580ac3369b1bdf1d8c0606ac8365817d646aa72"
target = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3"
path = "proofs/" + target + ".lean"
original_head = "655cbfaa612130e3a86a518ca88b1ad0aec80a26"
original_hash = "c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360"
source = (work / "w04-recovery-audit/sources" / (target + ".lean")).read_bytes()
assert len(source) == 8318 and hashlib.sha256(source).hexdigest() == original_hash
env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0", GIT_ALLOW_PROTOCOL="file")
def git(*args, data=None):
    return subprocess.check_output(["git","-C",str(dest),*args],input=data,env=env)
if dest.exists():
    assert git("rev-parse","HEAD").decode().strip()==base
    observed=git("diff","--cached","--name-only").decode().splitlines()
    assert observed in ([],[path])
else:
    dest.mkdir()
    git("init","-q")
alts = [work / "w04-browser-reconcile/canonical.git/objects",
        work / "w04-browser-reconcile/review-186884/exact/checkout/.git/objects",
        work / "w04-green-h2/checkout/.git/objects",
        work / "fleet-w04/a242879-clean-head/.git/objects",
        work / "lean-runtime/green14-checker-objects.git/objects"]
(dest/".git/objects/info/alternates").write_text("".join(str(d)+"\n" for d in alts if d.is_dir()))
assert git("cat-file","blob",original_head+":"+path) == source
def entries(rev, *paths):
    rows = {}
    for entry in git("ls-tree","-r","-z",rev,"--",*paths).split(b"\x00"):
        if entry:
            meta,name=entry.split(b"\t",1)
            rows[name.decode()] = meta.decode().split()[2]
    return rows
def module(p):
    prefix = "OMAReductions.R_" if p.startswith("reductions/") else "OMAStatements.S_"
    return prefix + re.sub(r"[^A-Za-z0-9_]","_",Path(p).stem)
catalog=entries(base,"reductions","statements")
mods={}
for name in catalog: mods.setdefault(module(name),[]).append(name)
queue=["reductions/"+target.rsplit(".H",1)[0]+".lean"]
registered={}
external={}
while queue:
    name=queue.pop()
    if name in registered: continue
    b=git("cat-file","blob",catalog[name])
    imported=[m for m in re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)",b.decode()) for m in m.split("--",1)[0].split()]
    registered[name]={"blob":catalog[name],"module":module(name),"imports":imported}
    assert mods[module(name)] == [name]
    for m in imported:
        if m.startswith(("OMAReductions.","OMAStatements.")):
            assert len(mods[m]) == 1
            queue.append(mods[m][0])
        else: external.setdefault(m,[]).append(name)
assert len(registered)==6 and list(external)==["FormalConjectures.ErdosProblems.«1052»"] and not entries(base,path)
git("config","index.version","4")
git("config","core.sparseCheckout","true")
git("config","core.sparseCheckoutCone","false")
(dest/".git/info/sparse-checkout").write_text("\n".join(["/tools/","/data/"]+["/"+x for x in sorted(registered)]+["/"+path])+"\n")
selected = entries(base,"tools","data",*registered,".github/ISSUE_TEMPLATE/config.yml")
required = sorted(set(selected.values()))
info=git("cat-file","--batch-check=%(objectname) %(objecttype)",data=("".join(s+"\n" for s in required)).encode()).decode().splitlines()
missing=[s for s,check in zip(required,info) if check.endswith(" missing")]
if missing:
    repo_dir=work/"w04-browser-reconcile/canonical.git"
    subprocess.run(["git","--git-dir="+str(repo_dir),"fetch","--no-tags","--no-write-fetch-head","--stdin","https://github.com/lefttosolve2/open-math-agents.git"],input=("".join(s+"\n" for s in missing)).encode(),check=True,timeout=140)
    for h in missing: assert git("cat-file","-t",h)==b"blob\n"
git("checkout","--detach","-f","-q",base)
for name,blob in selected.items():
    if name.startswith(("tools/","data/","reductions/")) and not (dest/name).exists():
        git("checkout-index","--",name)
(dest/path).parent.mkdir(exist_ok=True)
(dest/path).write_bytes(source)
git("add","--sparse","--",path)
tree=git("write-tree","--missing-ok").decode().strip()
raw=git("cat-file","commit",original_head)
author=re.search(rb"(?m)^author (.+) <(.+)> (\d+ [-+]\d+)$",raw)
assert author
env.update(GIT_AUTHOR_NAME=author[1].decode(),GIT_AUTHOR_EMAIL=author[2].decode(),GIT_AUTHOR_DATE=author[3].decode(),
           GIT_COMMITTER_NAME="Tharun",GIT_COMMITTER_EMAIL="87104995+tharunekam@users.noreply.github.com")
message=("Recover unitary-perfect-number step for Erdos 1052\n\n"
         "Retain parker-spec's unchanged proof from lefttosolve2/open-math-agents#108944.\n"
         "The required reduction is now present on canonical main.\n")
head=git("commit-tree",tree,"-p",base,data=message.encode()).decode().strip()
git("update-ref","--no-deref","HEAD",head,base)
assert git("diff-tree","--no-commit-id","--name-status","-r",base,head).decode()==("A\t"+path+"\n")
assert git("diff-index","--cached","--quiet",head,"--")==b"" and git("diff-files","--quiet","--")==b""
assert git("cat-file","blob",head+":"+path)==source
tracked=entries(head,"tools","data",*registered,path)
assert len(tracked)==109
body={"head":head,"tree":tree,"parent":base,"parent_tree":git("rev-parse",base+"^{tree}").decode().strip(),
      "source_PR":108944,"source_author":author[1].decode(),"source_PR_head":original_head,"path":path,"proof_blob":tracked[path],
      "proof_sha256":original_hash,"proof_bytes":len(source),"sole_diff":"A "+path,"registered":registered,"external":external,
      "authorized_check_target":"_root_.OMA.R_"+re.sub("[^A-Za-z0-9_]","_",target.rsplit(".H",1)[0])+".H3"}
(root/"candidate.json").write_text(json.dumps(body,indent=2)+"\n")
(root/"commit.raw").write_bytes(git("cat-file","commit",head))
print(head,tree,len(tracked),flush=True)
