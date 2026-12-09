"""Replay the complete compact eleven/twelve/thirteen-site certificate corpus with pinned stock Lean."""
from pathlib import Path
from hashlib import sha1,sha256
import os,json,re,shutil,sys,subprocess,time
packet=Path(__file__).resolve().parent; work,receipt=map(lambda p:Path(p).resolve(),sys.argv[1:3])
for p in [work,receipt,receipt/"logs",receipt/"objects"]:p.mkdir(exist_ok=True,parents=True)
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
git=lambda *args:subprocess.check_output(["git","-C",str(packet),*args],text=True).strip()
oid=lambda v:sha1(b"blob "+str(len(v)).encode()+b"\x00"+v).hexdigest()
sha=lambda v:sha256(v).hexdigest()
base=packet.parents[1]/"finite"
modules={}
for n,where in [("ReflectedSparseCore",base),("ReflectedGramCore",base),("PackedSubword",packet),("CompactObserverWalk",packet),("CompactClassifiedWalk",packet),("CompactBareDivide",packet)]:
    src=where/(n+".lean");raw=src.read_bytes();assert oid(raw)==git("rev-parse","HEAD:"+str(src.relative_to(Path(git("rev-parse","--show-toplevel")))))
    (work/src.name).write_bytes(raw)
for name in ["render-compact-nine-grams.py","render-compact-classified-walk.py","render-compact-h5-metric.py","render-compact-observer-walk.py","render-compact-twelve-rarity.py"]:
    subprocess.run([sys.executable,str(packet/name),str(work)],check=True)
groups=[("geometry",["ReflectedSparseCore","ReflectedGramCore","PackedSubword"]),("classification",["CompactObserverWalk","CompactClassifiedWalk"])]
generated=sorted(p.stem for p in work.glob("CompactNineGram*.lean"))
assert len(generated)==91
groups+= [("metric",(work/"CompactMetricSchedule.txt").read_text().split()),("compact-graphs",(work/"CompactClassSchedule.txt").read_text().split()),("signed-pairs",generated),("original-rarity",[f"CompactWalkR{r:02}" for r in range(1,36)]),("physical-rarity",(work/"CompactRaritySchedule.txt").read_text().split())]
files={x.stem:x for x in work.glob("*.lean")}
results={"revision":git("rev-parse","HEAD"),"lean":version,"outputs":{},"modules":modules}
def save(): (receipt/"receipt.json").write_text(json.dumps(results,indent=2)+"\n")
env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
for group,names in groups:
    for n in names:
        if n in modules:continue
        raw=files[n].read_bytes();src=raw.decode()
        imports=[v for v in re.findall(r"^(?:public )?import (\w+)$",src,re.M) if v in files]
        absent=[v for v in imports if not modules.get(v,{}).get("accepted")]
        if absent:modules[n]={"accepted":False,"blocked":absent};continue
        cmd=["lean","-j1","-M","4500","-s","65536","-o",n+".olean",n+".lean"]
        run=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        stdout=run.stdout.decode(errors="replace")
        ids=re.findall(r"^#print axioms (\S+)",src,re.M)
        axes={k:[v.strip() for v in val.split(",") if v.strip()] for k,val in re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout,re.M)}
        accepted=run.returncode==0 and "warning:" not in stdout and "sorryAx" not in stdout and all(any(v==q or v.endswith("."+q) for v in axes) for q in ids) and all(set(v)<={"propext","Quot.sound","Classical.choice"} for v in axes.values())
        record={"accepted":accepted,"exit":run.returncode,"source_blob":oid(raw),"source_sha256":sha(raw),"stdout_sha256":sha(run.stdout),"command":cmd,"axioms":axes,"imports":{v:modules[v]["olean_sha256"] for v in imports}}
        if accepted:
            products={}
            for suffix in [".lean",".olean",".olean.server",".olean.private"]:
                f=work/(n+suffix)
                if f.exists():shutil.copyfile(f,receipt/"objects"/f.name);products[f.name]=sha(f.read_bytes())
            record["olean_sha256"]=products[n+".olean"]
        (receipt/"logs"/(n+".log")).write_bytes(run.stdout);modules[n]=record
        print(n,"PASS" if accepted else stdout[:7500],flush=True)
        if len(modules)%10==0:save()
    results["outputs"][group]=sum(bool(modules.get(v,{}).get("accepted")) for v in names)
    save()
if not all(v.get("accepted") for v in modules.values()):sys.exit(1)
