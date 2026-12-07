"""Grade an independent unit-circle lemma using the pinned stock Lean binary and cache."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
name=sys.argv[2]
if name not in {"SquareSpokeSharpness","RegularSpokeMoments"}:raise ValueError(name)
source=here/(name+".lean")
shutil.copyfile(source,out/source.name)
env=dict(os.environ)
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
ver=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in ver or "819816b2e0a3" not in ver:raise RuntimeError(ver)
cmd=["lean","-j1","-o",name+".olean",source.name]
r=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=r.stdout.decode("utf8")
reports=dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log))
expect=set(re.findall(r"^#print axioms ([\w.]+)",source.read_text(encoding="utf8"),re.M))
allow={"Quot.sound","Classical.choice","propext"}
good=(r.returncode==0 and expect<=reports.keys() and all(not (set(filter(None,(c.strip() for c in a.split(","))))-allow) for a in reports.values()) and "uses 'sorry'" not in log)
receipt={"version":ver,"command":cmd,"exit":r.returncode,"stdout":log,"sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"commit":os.environ["GITHUB_SHA"],"passed":good}
(out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
print(log,flush=True)
if not good:raise SystemExit(1)
