import pathlib, sys, subprocess, re, json, hashlib, os, shutil
proof, formal, result = map(pathlib.Path,("proof","formal","result"))
result.mkdir(exist_ok=True)
def cmd(cwd,args):
    return subprocess.check_output(args,cwd=cwd,text=True,stderr=subprocess.STDOUT).strip()
pin=os.environ["SOURCE_PIN"]
assert cmd(proof,["git","rev-parse","HEAD"])==pin
assert cmd(formal,["git","rev-parse","HEAD"])=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert cmd(formal/".lake/packages/mathlib",["git","rev-parse","HEAD"])=="0df444a360eaa60ab8c11dca51a86af692955474"
report={"source":pin,"version":cmd(formal,["lean","--version"]),"toolchain":(formal/"lean-toolchain").read_text().strip(),"modules":[]}
for module,names in {"AxisDoubling":[],"DoublingSteps":["two_lifts","ordinary_doubling","square_doubling"],"JointDoubling":["square_one_doubling","square_two_doubling"],"ProjectionThirteen":["ordinary_ne_one_mod_thirteen","square_ne_one_mod_thirteen","trace_zero_square"]}.items():
    f=proof/"research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/periodic-screen/formal/"/(module+".lean")
    blob=f.read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",blob)
    shutil.copyfile(f,formal/f.name)
    args=["lake","env","lean","-DwarningAsError=true","-o",f".lake/build/lib/lean/{module}.olean",f.name]
    proc=subprocess.run(args,cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    resultRow={"module":module,"sha256":hashlib.sha256(blob).hexdigest(),"command":args,"stdout":proc.stdout,"exit":proc.returncode}
    report["modules"].append(resultRow)
    (result/"kernel-receipt.json").write_text(json.dumps(report,indent=2))
    print(module,proc.returncode,proc.stdout,flush=True)
    if proc.returncode: sys.exit(proc.returncode)
    for name in names:
        lines=[line for line in proc.stdout.splitlines() if ("A154258.AxisDoubling."+name+"'") in line]
        assert len(lines)==1,lines
        if "does not depend on any axioms" in lines[0]: continue
        found=re.search(r"depends on axioms:\s*\[([^\]]*)\]",lines[0])
        assert found and {a.strip() for a in found[1].split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},lines
