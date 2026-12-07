#!/usr/bin/env python3
"""Generate and check every literal/sparse root in separate Lean processes.
No native_decide, no sorry, no assumed acceptance. Raw logs are retained."""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys, time

source = pathlib.Path(sys.argv[1]).resolve()
out = pathlib.Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
mode = sys.argv[3] if len(sys.argv) > 3 else "sparse"
if mode not in ("sparse", "literal"):
    raise ValueError("invalid mode")
work = out / mode
work.mkdir(exist_ok=True)
def capture(cmd, log, timeout=120, cwd=None, env=None):
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=timeout)
        result, data = p.returncode, p.stdout
    except subprocess.TimeoutExpired as exc:
        result, data = 124, exc.stdout or b""
    (work / log).write_bytes(data)
    return result, data.decode(errors="replace"), round(time.monotonic()-start, 3)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
rc, raw, _ = capture(["node", str(source/"verify_mod75_dag.js"),
                      str(source/"mod75-dag.json")], "independent.json")
if rc: raise SystemExit("independent certificate failed")
rc, raw, _ = capture(["node",str(source/"generated-seeds/generate_seed_modules.js"),
                      str(source/"mod75-dag.json"),str(work),mode],"generation.json")
if rc: raise SystemExit("generation failed")
gen=json.loads(raw)
for name, path in [("RowDAGSoundness.lean",source/"RowDAGSoundness.lean"),
                   ("BitmaskRules.lean",source/"first-seed/BitmaskRules.lean")]:
    shutil.copyfile(path,work/name)
if mode=="sparse":
    shutil.copyfile(source/"generated-seeds/SparseRules.lean",work/"SparseRules.lean")
env=dict(os.environ, LEAN_PATH=str(work))
version=subprocess.check_output(["lean","--version"],text=True)
(work/"lean-version.txt").write_text(version)
if "4.33.1" not in version or "819816b2e0a3" not in version:
    raise SystemExit("wrong Lean toolchain")
receipt={"mode":mode,"toolchain":version.strip(),"certificate_sha256":sha(source/"mod75-dag.json"),
         "modules":[],"scope":"literal root rejection only; concrete Hall semantic link not checked"}
def write_receipt():
    (work/"kernel-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
def check(name, limit):
    p=work/name
    args=["lean","-j1","-o",str(p.with_suffix(".olean")),name]
    code, log, secs=capture(args,name+".log",limit,cwd=work,env=env)
    reports=[line for line in log.splitlines() if "depends on axioms:" in line or "does not depend on any axioms" in line]
    forbidden=("sorryAx","ofReduceBool","Lean.ofReduceBool")
    axioms=[]
    for line in reports:
        m=re.search(r"depends on axioms:\s*\[([^]]*)\]",line)
        if m: axioms.extend(a.strip() for a in m.group(1).split(",") if a.strip())
    accepted=(code==0 and bool(reports) and not any(x in log for x in forbidden)
              and not re.search(r"\bwarning:",log)
              and set(axioms)<= {"Classical.choice","propext","Quot.sound"})
    # BitmaskRules is a foundational import without a #print axioms command.
    if name=="BitmaskRules.lean":
        accepted=(code==0 and not re.search(r"\bwarning:",log) and not any(x in log for x in forbidden))
    receipt["modules"].append({"file":name,"sha256":sha(p),"exit_code":code,
        "seconds":secs,"axiom_reports":reports,"axioms":sorted(set(axioms)),"accepted":accepted})
    write_receipt()
    return accepted
foundations=["RowDAGSoundness.lean","BitmaskRules.lean"]+(["SparseRules.lean"] if mode=="sparse" else [])
for name in foundations:
    if not check(name,180): raise SystemExit("foundation failed: "+name)
for f in sorted(gen["files"],key=lambda f:(f["states"],f["name"])):
    # Isolated files; no repeated evaluation of the slow original cases.
    check(f["name"], min(600,max(60,30+f["states"]//2)))
receipt["all_roots_accepted"]=all(x["accepted"] for x in receipt["modules"])
write_receipt()
raise SystemExit(0 if receipt["all_roots_accepted"] else 1)
