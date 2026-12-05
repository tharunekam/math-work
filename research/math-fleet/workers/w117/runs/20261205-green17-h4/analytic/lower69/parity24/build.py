"""Check every direct Boolean elimination theorem and preserve each physical module's evidence."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,time
p=argparse.ArgumentParser();p.add_argument("phase",choices=["prepare","shard","link"]);p.add_argument("source",type=Path);p.add_argument("receipts",type=Path);p.add_argument("--index",type=int,default=0);p.add_argument("--shards",type=int,default=24)
a=p.parse_args();src=a.source.resolve();rc=a.receipts.resolve();rc.mkdir(parents=True,exist_ok=True);os.chdir(src)
spec=json.loads(Path("manifest.json").read_text())
assert (spec["base"],spec["all_steps"],spec["all_hints"],spec["empty"],spec["original_inputs_used"])==(34494,141069,6429216,203288,8053)
assert spec["source_binding"]["input.cnf"]=="eaa06374f2e556f63c639234dbff7641cffbc378afeaf65a683eb4c5731641a2"
assert spec["source_binding"]["trace.lrat"]=="af3525823399b81167799ec706325bf72aab53c58d3a5453127add05b51678ff"
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(name):
    s=Path(name+".lean");o=Path(name+".olean");cmd=["lean","-j1","-DElab.async=false","-o",str(o),str(s)]
    log=rc/(name+".log");tim=rc/(name+".time");t0=time.monotonic()
    with log.open("w") as f:
        pr=subprocess.run(["/usr/bin/time","-f","%M","-o",str(tim),*cmd],stdout=f,stderr=subprocess.STDOUT,env={**os.environ,"LEAN_PATH":str(src)})
    text=log.read_text();j={"name":name,"command":cmd,"returncode":pr.returncode,"elapsed":round(time.monotonic()-t0,3),"peak_kib":int(tim.read_text().strip().splitlines()[-1]),"source_sha256":digest(s),"object_sha256":digest(o) if pr.returncode==0 else None,"axioms":re.findall(r"^'.*(?:does not depend on any axioms|depends on axioms:.*)$",text,re.M)}
    (rc/(name+".json")).write_text(json.dumps(j,sort_keys=True)+"\n");print(name,j["returncode"],j["elapsed"],j["peak_kib"],flush=True)
    if pr.returncode or re.search(r"\bwarning:|\berror:",text):
        print(text[-13000:],flush=True);raise SystemExit(1)
    return o
if a.phase=="prepare":
    names=["BoolElimBase"]+[p.stem for p in sorted(src.glob("BoolClauses*.lean"))]+[p.stem for p in sorted(src.glob("BoolInput[0-9]*.lean"))]+["BoolInputModel"]
    names.extend(spec["pages"][i]["module"] for i in [0,len(spec["pages"])//2,len(spec["pages"])-1])
elif a.phase=="shard":
    names=[pg["module"] for pg in spec["pages"] if pg["page"]%a.shards==a.index]
else:
    names=[f"BoolFacts{pg['page']:04}" for pg in spec["pages"]]
objects=[str(check(n)) for n in names]
archive=rc/(a.phase+(str(a.index) if a.phase=="shard" else "")+"-objects.tar.xz")
subprocess.run(["tar","-cJf",str(archive),"--",*objects],check=True)
if a.phase=="link":
    last=rc/(names[-1]+".log")
    assert "Green17BoolProof.no_model" in last.read_text()
    print(last.read_text().strip(),flush=True)
