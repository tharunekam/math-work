"""Render the complete eleven-site Lean dependency graph and record its exact source identities."""
from pathlib import Path
from hashlib import sha1
import json,re,subprocess,sys

def blob(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def committed(path):
    id=subprocess.check_output(["git","-C",str(path.parent),"rev-parse","HEAD:./"+path.name],text=True).strip()
    raw=subprocess.check_output(["git","-C",str(path.parent),"cat-file","blob",id])
    assert blob(raw)==id
    return raw

def save(path,data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf8")

def render(packet,work,receipt):
    run=packet.parents[1]
    work.mkdir(exist_ok=True,parents=True)
    (receipt/"logs").mkdir(exist_ok=True,parents=True)
    steps=[("make-four-hue-gram-pages.py",[packet/"four-hue-seven.gram",work]),
           ("make-anchored-upper-pages.py",[packet/"anchored-five-hue.gram",packet/"anchored-inclusions.pack",work]),
           ("make-six-pin-signed-pages.py",[packet,work]),("make-six-pin-single-census.py",[packet,work,0]),
           ("make-six-pin-single-census.py",[packet,work,1]),("make-six-pin-pair-census.py",[packet,work]),
           ("make-six-pin-physical-joins.py",[packet,work]),("make-direct-six-normalization.py",[packet,work]),
           ("make-six-pin-final-boundary.py",[packet,work]),("make-seven-direct-stars.py",[packet,work]),
           ("make-seven-direct-normalization.py",[packet,work]),("make-seven-registered.py",[packet,work])]
    generators=[]
    for idx,(script,args) in enumerate(steps):
        content=committed(packet/script);program=work/script;program.write_bytes(content)
        proc=subprocess.run([sys.executable,str(program),*map(str,args)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (receipt/"logs"/(f"generator{idx:02}.log")).write_bytes(proc.stdout)
        assert proc.returncode==0,(script,proc.stdout[-12000:])
        generators.append({"script":script,"blob":blob(content),"output":json.loads(proc.stdout)})
    save(receipt/"generators.json",generators)
    paths={p.stem:p for p in work.glob("*.lean")}
    for folder in (packet,run/"finite",run/"lines"):
        for f in folder.glob("*.lean"):
            if f.stem not in paths:paths[f.stem]=f
    deps={};source={};generated={}
    def visit(n):
        if n in deps:return
        f=paths[n]
        if f.parent==work:raw=f.read_bytes();generated[n]=True
        else:raw=committed(f);(work/(n+".lean")).write_bytes(raw);generated[n]=False
        source[n]=blob(raw)
        imports=[]
        for m in re.finditer(r"^(?:public )?import ([^\n]+)$",raw.decode(),re.M):
            for dep in m.group(1).split():
                if dep.startswith("--"):break
                if dep in paths:imports.append(dep)
                else:assert dep.startswith(("Mathlib","Init","Std","Lean","FormalConjectures","OMAStatements")),(n,dep)
        deps[n]=sorted(set(imports))
        for dep in imports:visit(dep)
    visit("CappedElevenRigidity")
    save(receipt/"all-source-closure.json",{n:{"blob":source[n],"imports":deps[n],"generated":generated[n]} for n in sorted(deps)})
    return deps,source,generated

if __name__=="__main__":
    packet=Path(__file__).resolve().parent
    work,receipt=map(lambda x:Path(x).resolve(),sys.argv[1:3])
    deps,source,generated=render(packet,work,receipt)
    print(json.dumps({"modules":len(deps),"raw":sum(not g for g in generated.values()),"generated":sum(generated.values()),"root":source["CappedElevenRigidity"]}))
