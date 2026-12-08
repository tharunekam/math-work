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
names_by_module={"KernelPratt":["prime_of_checked"],"KnownOrder":["prime_of_large_order"]}
for name in sys.argv[1:]: names_by_module[name]=["root_prime","residual_prime","original_representation"]
for module,names in names_by_module.items():
    location="research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/explicit-nonaxis-primes/lean/"
    if module=="KernelPratt": location="research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/"
    f=proof/location/(module+".lean")
    blob=f.read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",blob)
    shutil.copyfile(f,formal/f.name)
    args=["lake","env","lean","-Dpp.width=12000","-DwarningAsError=true","-o",f".lake/build/lib/lean/{module}.olean",f.name]
    proc=subprocess.run(args,cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    resultRow={"module":module,"sha256":hashlib.sha256(blob).hexdigest(),"command":args,"stdout":proc.stdout,"exit":proc.returncode}
    report["modules"].append(resultRow)
    (result/"kernel-receipt.json").write_text(json.dumps(report,indent=2))
    print(module,proc.returncode,proc.stdout,flush=True)
    if proc.returncode: sys.exit(proc.returncode)
    for name in names:
        lines=[line for line in proc.stdout.splitlines() if ("A154258."+({"KnownOrder":"Pocklington"}.get(module,module))+"."+name+"'") in line]
        assert len(lines)==1,lines
        if "does not depend on any axioms" in lines[0]: continue
        found=re.search(r"depends on axioms:\s*\[([^\]]*)\]",lines[0])
        assert found and {a.strip() for a in found[1].split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},lines
