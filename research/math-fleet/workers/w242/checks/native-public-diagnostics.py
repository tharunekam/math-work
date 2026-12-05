import json, os, resource, shutil, subprocess, sys
from pathlib import Path

work = Path(os.environ["DWORK"]) / "run"
math = work / "mathlib"
core = work / "lean/lib/lean"
diag = work / "diag"
diag.mkdir(exist_ok=True)
modules = dict(json.loads((work.parent / "inputs.json").read_text()))
roots = [diag]
for base in os.environ.get("LEAN_PATH", "").split(os.pathsep):
    if base:
        p = Path(base)
        roots.append((p if p.is_absolute() else math / p).resolve())
roots.extend([core, math / ".lake/build/lib/lean"])
roots.extend(p / ".lake/build/lib/lean" for p in (math / ".lake/packages").iterdir())
roots = list(dict.fromkeys(p for p in roots if p.exists()))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,roots)), LEAN_NUM_THREADS="1")
cpu = str(min(os.sched_getaffinity(0)))
def setup(name):
    art = {}
    for root in reversed(roots):
        for path in root.rglob("*.olean"):
            module = ".".join(path.relative_to(root).with_suffix("").parts)
            sig = path.with_suffix(".ir.sig")
            ir = path.with_suffix(".ir")
            irs = ([str(sig)] + ([str(ir)] if ir.is_file() else [])) if sig.is_file() else []
            art[module] = [[str(path)],irs]
    target = diag / "setup.json"
    target.write_text(json.dumps(dict(name=name,isModule=True,importArts=art,dynlibs=[],plugins=[],options={},**{"package?":None,"imports?":None})))
    return target
def check(name,source):
    dest = diag / (name.replace(".","/")+".lean")
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_text(source)
    cmd = ["taskset","-c",cpu,str(work/"lean/bin/lean"),"-j1","--setup="+str(setup(name)),"-o",str(dest.with_suffix(".olean")),str(dest)]
    start = os.times().elapsed
    p = subprocess.run(cmd,cwd=diag,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=diag / (name+".log"); log.write_text(p.stdout)
    print(name,"exit",p.returncode,"seconds",round(os.times().elapsed-start,1),"max-RSS-KiB",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,flush=True)
    if p.stdout: print(p.stdout[:5800],flush=True)
    if p.returncode:
        for suffix in [".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"]:
            dest.with_suffix(suffix).unlink(missing_ok=True)
    return p.returncode == 0
def space():
    return round(shutil.disk_usage(work).free/2**20)
def trim(path):
    removed=0
    for suffix in ["*.olean.server","*.olean.private","*.ilean","*.ilean.hash","*.c.hash","*.c"]:
        for f in path.rglob(suffix):
            if f.is_file():removed+=f.stat().st_size;f.unlink()
    return removed
def expand():
    removed=trim(core)
    print("Pruned core server/private MiB",round(removed/2**20),"free MiB",space(),flush=True)
    archives=sorted((work/"cache").glob("*.ltar"))
    for i in range(0,len(archives),40):
        group=archives[i:i+40]
        subprocess.run([str(work/"lean/bin/leantar"),"--jobs","1","-x",*map(str,group)],check=True,cwd=math,stdout=subprocess.DEVNULL)
        for f in group:f.unlink()
        trim(math/".lake")
        if i%400==0:print("expanded",i+len(group),"/",len(archives),"free MiB",space(),flush=True)
        if space()<650:raise SystemExit("Paused expansion with 650 MiB filesystem headroom")
    print("expanded all",len(archives),"free MiB",space(),flush=True)
def diagnostic(source,extra=()):
    lines=source.splitlines()
    imports=[]
    while lines and lines[0].startswith("import "): imports.append(lines.pop(0).removeprefix("import "))
    imports=list(dict.fromkeys([*imports,*extra]))
    return "module\n"+"".join("public import "+i+"\n" for i in imports)+"\n@[expose] public section\n"+"\n".join(lines)+"\n"
step=sys.argv[1]
if step=="probe":
    if not check("PublicProbe","module\npublic import Lean.Elab.Tactic.Omega\n@[expose] public section\ntheorem publicProbe (n : Nat) : n+1>n := by omega\n#print axioms publicProbe\n"):sys.exit(1)
elif step=="expand": expand()
elif step=="check":
    failed = []
    for m in sys.argv[2:]:
        if not check(m, diagnostic(modules[m])):
            failed.append(m)
    if failed:
        print("Failed modules:", ", ".join(failed), flush=True)
        sys.exit(1)
