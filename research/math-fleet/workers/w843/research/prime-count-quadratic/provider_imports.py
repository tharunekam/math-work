"""Measure the original transitive local imports of the two released Jacobsthal theorems."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

repo=Path(sys.argv[1])
out=Path(sys.argv[2])
out.parent.mkdir(parents=True,exist_ok=True)
head="adc7f1241b42e322a6451854ab7e4b4c146bf78a"
def git(*args):
    return subprocess.check_output(["git","-C",str(repo),*args])
if git("rev-parse","HEAD").decode().strip()!=head:
    raise ValueError("provider commit differs")
tree={}
for line in git("ls-tree","-r","HEAD","--","lean").decode().splitlines():
    meta,path=line.split("\t",1)
    if path.endswith(".lean"):
        tree[path[5:-5].replace("/",".")]=(path,meta.split()[-1])
roots=["OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound",
       "OAI.NumberTheory.Jacobsthal.Conclusions.IteratedLogBound"]
cached={}
def read(name):
    if name in cached: return cached[name]
    path,blob=tree[name]
    local=repo/path
    raw=local.read_bytes() if local.is_file() else git("cat-file","blob",blob)
    from hashlib import sha1
    if sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()!=blob:
        raise ValueError("provider blob differs "+name)
    # Lean import commands precede declarations. Remove nested block comments and line comments
    # before taking the initial header so examples in module documentation cannot become edges.
    original=raw.decode("utf-8-sig")
    depth=0; clean=[]; i=0
    while i<len(original):
        if original.startswith("/-",i):
            if not depth: clean.append(" ")
            depth+=1;i+=2;continue
        if depth and original.startswith("-/",i):
            depth-=1;i+=2;continue
        if not depth and original.startswith("--",i):
            end=original.find("\n",i)
            if end<0: break
            clean.append("\n");i=end+1;continue
        if depth:
            if original[i]=="\n": clean.append("\n")
        else: clean.append(original[i])
        i+=1
    imports=[]
    for line in "".join(clean).splitlines():
        line=line.strip()
        if not line or line in {"module","prelude"}:continue
        match=re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(.+)",line)
        if not match:break
        imports.extend(x.replace("«","").replace("»","") for x in match.group(1).split() if x not in {"all","meta"})
    cached[name]={"path":path,"blob":blob,"sha256":sha256(raw).hexdigest(),"bytes":len(raw),"imports":imports}
    return cached[name]
summaries={}
for root in roots:
    seen=set();pending=[root];excluded=set()
    while pending:
        node=pending.pop()
        if node in seen:continue
        seen.add(node)
        row=read(node)
        for dep in row["imports"]:
            if dep in tree:pending.append(dep)
            else:excluded.add(dep)
    summaries[root]={"reachable_local_modules":len(seen),"reachable_source_bytes":sum(cached[n]["bytes"] for n in seen),
        "external_module_imports":sorted(excluded),"local_modules":sorted(seen)}
for root in roots:
    if not summaries[root]["reachable_local_modules"]>1:
        raise ValueError("incomplete root import parsing")
answer={"source_repo":"openai/math","commit":head,"toolchain":"leanprover/lean4:v4.34.1",
    "scope":"Direct transitive local source imports; precompiled external imports and declarations that are unreachable inside these files are listed separately. This is not a Lean axiom audit or a single-file byte lower bound.",
    "roots":summaries,"source_identity":cached}
out.write_text(json.dumps(answer,sort_keys=True,indent=2)+"\n",encoding="utf-8")
print(json.dumps({name:{k:r[k] for k in ["reachable_local_modules","reachable_source_bytes"]} for name,r in summaries.items()}))
