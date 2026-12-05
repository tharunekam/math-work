"""Check all four thousand two hundred fifty-seven input annotations against the original model."""
from pathlib import Path
import os,sys,json,re,subprocess,hashlib,time
root=Path.cwd().resolve();src=Path(sys.argv[1]).resolve();results=Path(sys.argv[2]).resolve();results.mkdir(parents=True,exist_ok=True)
os.chdir(src)
spec=json.loads(Path("manifest.json").read_text());assert spec["original_inputs_used"]==4257
mods=[p.stem for p in sorted(src.glob("BoolClauses*.lean"))]+[p.stem for p in sorted(src.glob("BoolInput[0-9]*.lean"))]+["BoolInputModel"]
modules=mods+[p.stem for p in sorted(src.glob("Orig138_*.lean"))]+["OriginalInputs138"]
assert len(list(src.glob("Orig138_*.lean")))==67
total=0;rows=[]
for name in modules:
    lean=Path(name+".lean");obj=Path(name+".olean")
    log=results/(name+".log");tim=results/(name+".time")
    command=["lean","-j1","-DElab.async=false","-o",str(obj),str(lean)]
    t=time.monotonic()
    with log.open("w") as out:
        result=subprocess.run(["/usr/bin/time","-f","%M","-o",str(tim),*command],stdout=out,stderr=subprocess.STDOUT,env={**os.environ,"LEAN_PATH":str(src)+":"+os.environ.get("LEAN_PATH","")})
    data=log.read_text()
    if result.returncode or re.search(r"\bwarning:|\berror:",data):
        print(name,data[-10000:],flush=True);raise SystemExit(1)
    rows.append({"name":name,"source_sha256":hashlib.sha256(lean.read_bytes()).hexdigest(),"object_sha256":hashlib.sha256(obj.read_bytes()).hexdigest(),"elapsed":round(time.monotonic()-t,3),"peak_kib":int(tim.read_text().strip()),"axioms":data.strip()})
    if name.startswith("Orig138_"):total+=lean.read_text().count(" := blocked_of_eval ")
    print(name,rows[-1]["elapsed"],flush=True)
assert total==4257
assert "Green17Prefix138.original_inputs" in rows[-1]["axioms"]
(results/"input-objects.json").write_text(json.dumps({"models_bound":total,"physical_modules":rows},indent=2)+"\n")
subprocess.run(["tar","-cJf",str(results/"geometric-binding-objects.tar.xz"),"--",*[n+".olean" for n in modules]],check=True)
