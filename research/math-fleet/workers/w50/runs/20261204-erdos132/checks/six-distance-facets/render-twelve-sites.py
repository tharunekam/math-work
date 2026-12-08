"""Render the full twelve-site two-rare-distance DAG on the previously registered seven-pin banks."""
import importlib.util,json,re,subprocess,sys
from pathlib import Path

def render(packet,work,receipt):
    spec=importlib.util.spec_from_file_location("eleven_sources",packet/"render-capped-eleven.py")
    prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
    prior.render(packet,work,receipt)
    reports=[]
    for name in ["make-twelve-five-tables.py","make-twelve-five-registered.py"]:
        raw=prior.committed(packet/name);src=work/name;src.write_bytes(raw)
        p=subprocess.run([sys.executable,str(src),str(packet),str(work)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (receipt/"logs"/(name+".log")).write_bytes(p.stdout)
        assert p.returncode==0,(name,p.stdout[-16000:])
        reports.append({"source":prior.blob(raw),"name":name,"result":json.loads(p.stdout)})
    prior.save(receipt/"twelve-generators.json",reports)
    run=packet.parents[1]
    loc={p.stem:p for p in work.glob("*.lean")}
    for folder in [run/"lines",run/"finite",packet]:
        for p in folder.glob("*.lean"):loc[p.stem]=p
    deps={};source={};generated={}
    def visit(n):
        if n in deps:return
        p=loc[n]
        if p.parent==work:raw=p.read_bytes();generated[n]=True
        else:raw=prior.committed(p);(work/(n+".lean")).write_bytes(raw);generated[n]=False
        source[n]=prior.blob(raw);decl=[]
        for line in raw.decode().splitlines():
            words=re.match(r"^(?:public )?import (.+)$",line)
            if not words:continue
            for imp in words.group(1).split():
                if imp.startswith("--"):break
                if imp in loc:decl.append(imp)
                else:assert imp.startswith(("Init","Std","Lean","Mathlib","OMAStatements","FormalConjectures")),(n,imp)
        deps[n]=sorted(set(decl))
        for m in deps[n]:visit(m)
    visit("TwelveSiteRarity")
    prior.save(receipt/"all-source-closure.json",{n:{"blob":source[n],"imports":deps[n],"generated":generated[n]} for n in sorted(deps)})
    return deps,source,generated

if __name__=="__main__":
    packet=Path(__file__).resolve().parent
    work,receipt=map(lambda x:Path(x).resolve(),sys.argv[1:3])
    deps,source,generated=render(packet,work,receipt)
    print(json.dumps({"root":source["TwelveSiteRarity"],"modules":len(deps),"generated":sum(generated.values())}))
