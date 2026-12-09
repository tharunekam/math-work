"""Reproduce every uncapped sparse-seven input and the final concrete physical target."""
from pathlib import Path
import importlib.util
import json
import re
import subprocess
import sys
import tarfile
from hashlib import sha256

def render(packet,work,receipts,unrestricted=False):
    p=packet/"render-capped-eleven.py"
    spec=importlib.util.spec_from_file_location("original_capped",p)
    old=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    old.render(packet,work,receipts)
    def command(args):
        run=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout.decode(errors="replace")[-3000:])
        return run.stdout.decode().strip()
    # Restore the exact canonical source of the verified terminal tables.
    archive=packet/"uncapped-seven-terminal-stock.tar.gz"
    if sha256(archive.read_bytes()).hexdigest()!="40fec0100d859294ca8c701799c3dfeca8a15c5f285ea129567b518d99a06629":
        raise ValueError("terminal receipt digest")
    with tarfile.open(archive) as tar:
        for m in tar.getmembers():
            if m.name.startswith("sources/") and m.name.endswith(".lean"):
                (work/Path(m.name).name).write_bytes(tar.extractfile(m).read())
    program="""const fs=require('node:fs'),path=require('node:path'),p=process.argv[1],o=process.argv[2];
const bank=JSON.parse(fs.readFileSync(path.join(p,'seven-anchor-word-banks.json'))),load=n=>require(path.join(p,n));
const report=load('check-eleven-sparse-seven-four-hue.js')(bank,true);
fs.writeFileSync(path.join(o,'registered-observers.json'),JSON.stringify(report));
const direct=path.join(p,'seven-star-direct'),packs=fs.readdirSync(direct).filter(n=>n.endsWith('.pack')).map(n=>fs.readFileSync(path.join(direct,n),'utf8'));
const selected=load('cover-uncapped-heavy-stars.js')(bank,packs),trees=load('cover-uncapped-heavy-hues.js')(bank,selected);
fs.writeFileSync(path.join(o,'selected-heavy.json'),JSON.stringify(selected));
load('render-uncapped-heavy-catalog.js')(bank,selected,trees,o);
const gram=load('render-uncapped-eleven-gram-inclusions.js');for(const [name,src] of gram.render(gram.embeddings(bank,report.proof.obstructions)))fs.writeFileSync(path.join(o,name+'.lean'),src);
const counts=load('render-uncapped-observer-registration.js').render(report,o);
load('render-uncapped-registration-histograms.js')(bank,report,o);console.log(JSON.stringify(counts));"""
    counts=json.loads(command(["node","-e",program,str(packet),str(work)]))
    assert counts["observedTriangles"]==13925 and counts["differentHistograms"]==810
    commands=[("render-uncapped-heavy-links.py",[packet,work/"selected-heavy.json",work]),
              ("render-uncapped-registration-denials.py",[packet,work/"registered-observers.json",work]),
              ("render-uncapped-complete-seven.py",[work])]
    if unrestricted:
        commands.append(("render-uncapped-complete-six.py",[work]))
    logs={}
    for name,args in commands:
        logs[name]=command([sys.executable,str(packet/name),*map(str,args)])
    (receipts/"uncapped-generators.json").write_text(json.dumps({"counts":counts,"physical":logs},indent=2)+"\n")
    paths={p.stem:p for p in work.glob("*.lean")}
    base=packet.parents[1]
    for folder in (packet,base/"finite",base/"lines"):
        for f in folder.glob("*.lean"):
            paths.setdefault(f.stem,f)
    deps,source,generated={},{},{}
    def visit(n):
        if n in deps:return
        f=paths[n]
        if f.parent!=work:(work/f.name).write_bytes(old.committed(f))
        raw=(work/f.name).read_bytes();source[n]=old.blob(raw);generated[n]=f.parent==work
        imports=[]
        for spec in re.findall(r"^(?:(?:public|private|meta) )*import ([^\n]+)$",raw.decode(),re.M):
            for item in spec.split("--",1)[0].split():
                if item in paths:imports.append(item)
                elif item.split(".")[0] not in {"Mathlib","Init","Std","Lean","FormalConjectures","OMAStatements","Aesop","Batteries","Qq"}:
                    raise FileNotFoundError((n,item))
        deps[n]=list(dict.fromkeys(imports))
        for item in deps[n]:visit(item)
    visit("UncappedElevenCanonical" if unrestricted else "UncappedSparseSevenComplete")
    return deps,source,generated

if __name__=="__main__":
    packet=Path(__file__).resolve().parent
    work,receipts=[Path(v).resolve() for v in sys.argv[1:]]
    deps,source,generated=render(packet,work,receipts)
    (receipts/"uncapped-source-closure.json").write_text(json.dumps({n:{"imports":v,"blob":source[n]} for n,v in deps.items()},indent=2)+"\n")
    print(json.dumps({"total":len(deps),"endpoint":source["UncappedSparseSevenComplete"]}))
