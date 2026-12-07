"""Audit exact stock arithmetic pages or the characteristic-zero transfer and a physical example."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
stage=sys.argv[2]
arity=int(sys.argv[3]) if len(sys.argv)>3 else 0
shard=int(sys.argv[4]) if len(sys.argv)>4 else 0
parts=int(sys.argv[5]) if len(sys.argv)>5 else 1
if not 0<=shard<parts: raise ValueError((shard,parts))
inv=json.loads((here/"checker-pins.json").read_text(encoding="utf-8"))
source={}
for n,sha in inv["base"].items():
    source[n]=(here.parent/"seven-first-cross-stock"/(n+".lean"),sha)
for n,sha in inv["own"].items():
    source[n]=(here/(n+".lean"),sha)
source["ObserverPaletteReindex"]=(here.parent/"three-fresh-spoke-lengths"/"ObserverPaletteReindex.lean",inv["reindex"])
ver=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in ver or "819816b2e0a3" not in ver:raise ValueError(ver)
steps=["FourSpokeCertificateCore","SpokeResidueCore","CompactSpokeCore"]
if stage=="physical":
    steps+=["FourSpokeChart","IntegerPolynomialTape","FourSpokeTapeChart","SpokeResultantTransfer",
            "SpokeResidueSoundness","CompactSpokePhysical","CompactSevenData","CompactSevenPhysical","ObserverPaletteReindex","CompactSpokeProgression"]
else:
    gen=out/"generated";gen.mkdir(exist_ok=True)
    subprocess.run(["node",str(here/"verify.mjs"),str(arity),str(gen)],check=True)
    mods=sorted(gen.glob("*.lean"),key=lambda x:tuple(int(t) for t in x.stem.removeprefix("CompactRow").split("_")))
    for j,path in enumerate(mods):
        if j%parts==shard:
            source[path.stem]=(path,hashlib.sha256(path.read_bytes()).hexdigest());steps.append(path.stem)
    if len(steps)==3: raise ValueError("empty arithmetic shard")
env=dict(os.environ)
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
receipt={"version":ver,"head":os.environ["GITHUB_SHA"],"source_provider":inv["prerequisite"],"stage":stage,
         "arity":arity,"shard":shard,"parts":parts,"modules":[]}
for name in steps:
    path,sha=source[name]
    text=path.read_bytes()
    if hashlib.sha256(text).hexdigest()!=sha:raise ValueError((name,sha))
    (out/(name+".lean")).write_bytes(text)
    cmd=["lean","-j1","-o",name+".olean",name+".lean"]
    p=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=p.stdout.decode("utf-8")
    print(name,log,flush=True)
    need=set(re.findall(r"^#print axioms ([\w.]+)",text.decode("utf-8"),re.M))
    audit=dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log))
    bad={a.strip() for names in audit.values() for a in names.split(",") if a.strip()}-{"Quot.sound","propext","Classical.choice"}
    good=p.returncode==0 and need<=audit.keys() and not bad and "uses 'sorry'" not in log
    row={"module":name,"sha256":sha,"command":cmd,"stdout":log,"exit":p.returncode,"audited":sorted(need),"passed":good}
    if good:row["olean_sha256"]=hashlib.sha256((out/(name+".olean")).read_bytes()).hexdigest()
    receipt["modules"].append(row)
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
    if not good:raise SystemExit(1)
