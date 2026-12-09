"""Materialize only the declared transitive closure for the unrestricted twelve-site proof."""
from pathlib import Path
from hashlib import sha1
import importlib.util,json,re,subprocess,sys

def render(packet,work,receipt,unrestricted=True):
    spec=importlib.util.spec_from_file_location("legacy",packet/"render-uncapped-physical-endpoint.py")
    old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    old.render(packet,work,receipt)
    generators=["render-compact-nine-grams.py","render-compact-classified-walk.py","render-compact-observer-walk.py",
                "render-compact-twelve-rarity.py","render-compact-physical-pairs.py"]
    for generator in generators:
        subprocess.run([sys.executable,str(packet/generator),str(work)],check=True)
    dirs=(packet,packet.parents[1]/"finite",packet.parents[1]/"lines")
    files={p.stem:p for p in work.glob("*.lean")}
    for folder in dirs:
        for f in folder.glob("*.lean"):files.setdefault(f.stem,f)
    rootdir=Path(subprocess.check_output(["git","-C",str(packet),"rev-parse","--show-toplevel"],text=True).strip())
    graph,source,generated={},{},{}
    def visit(n):
        if n in graph:return
        p=files[n];source0=p.read_bytes()
        digest=sha1(b"blob "+str(len(source0)).encode()+b"\0"+source0).hexdigest()
        if p.parent!=work:
            frozen=subprocess.check_output(["git","-C",str(rootdir),"rev-parse","HEAD:"+p.relative_to(rootdir).as_posix()],text=True).strip()
            assert digest==frozen,(n,digest,frozen)
            (work/p.name).write_bytes(source0)
        source[n]=digest;generated[n]=p.parent==work
        imports=[]
        for line in re.findall(r"^(?:(?:public|private|meta) )*import ([^\n]+)$",source0.decode(),re.M):
            for mod in line.split("--",1)[0].split():
                if mod in files:imports.append(mod)
                elif mod.split(".")[0] not in {"Mathlib","Init","Std","Lean","FormalConjectures","OMAStatements","Aesop","Batteries","Qq"}:
                    raise FileNotFoundError((n,mod))
        graph[n]=list(dict.fromkeys(imports))
        for parent in graph[n]:visit(parent)
    visit("TwelveCompactCanonical")
    return graph,source,generated
