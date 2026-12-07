import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
ver=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in ver or "819816b2e0a3" not in ver: raise ValueError(ver)
subprocess.run(["node",str(here/"verify.mjs"),str(out)],check=True)
manifest=json.loads((here/"models.json").read_text(encoding="utf-8"))
shutil.copyfile(here/"ExplicitOldSpoke.lean",out/"ExplicitOldSpoke.lean")
groups={"small":{7,8,9,10,12,13,14},"large":{15,16,18,20,22,24,30}}
keep=groups[sys.argv[2]]
steps=[("ExplicitOldSpoke",manifest["common_sha256"])]+[("Extremizer"+str(r["m"]),r["source_sha256"]) for r in manifest["models"] if r["m"] in keep]
receipt={"version":ver,"head":os.environ["GITHUB_SHA"],"steps":[]}
env=dict(os.environ)
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
for name,sha in steps:
    source=out/(name+".lean")
    if hashlib.sha256(source.read_bytes()).hexdigest()!=sha: raise ValueError(name)
    cmd=["lean","-j1","-o",name+".olean",name+".lean"]
    p=subprocess.run(cmd,env=env,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=p.stdout.decode("utf-8")
    print(name,log,flush=True)
    reports=dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log))
    need=set(re.findall(r"^#print axioms ([\w.]+)",source.read_text(encoding="utf8"),re.M))
    invalid={c.strip() for v in reports.values() for c in v.split(",") if c.strip()}-{"propext","Quot.sound","Classical.choice"}
    good=p.returncode==0 and need<=reports.keys() and not invalid and "uses 'sorry'" not in log
    receipt["steps"].append({"source":name,"sha256":sha,"command":cmd,"stdout":log,"exit":p.returncode,"expected":sorted(need),"passed":good})
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    if not good: raise SystemExit(1)
