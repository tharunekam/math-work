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
names_by_module={"KernelPratt":["prime_of_checked"],"KnownOrder":["prime_of_large_order"],"CubicOrder":["prime_of_cubic_factor_congruences","prime_of_cubic_order"],"CompanionData":[],"CompanionFermat":["alternate_composite"],"SameShellData":[],"SameShellPrime":["p_prime","explicit_shell_location","explicit_local_agreement","double_label"],"SameShellSmallFibers":["square_requires_large_shift","small_free_prime_unique"]}
for module,names in names_by_module.items():
    location="research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/explicit-nonaxis-primes/lean/"
    if module=="KernelPratt": location="research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/"
    if module == "CubicOrder" or module.startswith(("SameShell","Companion")): location="research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/simultaneous-3-and-11/three-inputs/fixed-small-prime-menu/explicit-local-companions/lean/"
    f=proof/location/(module+".lean")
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
        prefix="A154258."+({"KnownOrder":"Pocklington","CubicOrder":"Pocklington","CompanionFermat":"LocalCompanion","SameShellPrime":"SameShell","SameShellSmallFibers":"SameShell"}.get(module,module))+"."+name
        pattern=r"'"+re.escape(prefix)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        matches=list(re.finditer(pattern,proc.stdout,re.S))
        assert len(matches)==1,(prefix,proc.stdout)
        body=matches[0].group(1) or ""
        actual={x.strip() for x in body.split(",") if x.strip()}
        assert actual<={"propext","Classical.choice","Quot.sound"},(prefix,actual)
