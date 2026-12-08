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
group=int(sys.argv[1])
stage=sys.argv[2]
profile=proof/"research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/simultaneous-3-and-11/three-inputs/fixed-small-prime-menu/true-prime-square-realizations/lean/"
targets=json.loads((profile/"positive-targets.json").read_text())
shard=[r["id"] for r in targets if (int(r["id"])-1)%7==group]
assert shard and stage in ("fibers","primes")
assert (formal/".lake/build/lib/lean").is_dir()
(result/"generated").mkdir(exist_ok=True)
if stage=="fibers":
    names_by_module={"KernelPratt":["prime_of_checked"],"KnownOrder":["prime_of_large_order"],"ShortProfile":["exact_short_fiber"]}
    names_by_module.update({"TrueProfile"+i:["checked","complete","positive_labels","positive_short_conditions"] for i in shard})
else:
    names_by_module={"Positive"+i:["original_primes"] for i in shard}
for module,names in names_by_module.items():
    location="research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/explicit-nonaxis-primes/lean/"
    if module=="KernelPratt": location="research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/"
    f=proof/location/(module+".lean")
    if module=="ShortProfile" or module.startswith("TrueProfile"):
        f=profile/(module+".lean")
    if module.startswith("Positive"):
        f=result/"generated"/(module+".lean")
        subprocess.run(["/usr/bin/python3","-I",str(profile/"generate-pratt.py"),str(profile/"positive-targets.json"),module[len("Positive"):],str(f)],check=True)
    blob=f.read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",blob)
    shutil.copyfile(f,formal/f.name)
    args=["lake","env","lean","-DwarningAsError=true","-o",f".lake/build/lib/lean/{module}.olean",f.name]
    proc=subprocess.run(args,cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    resultRow={"module":module,"sha256":hashlib.sha256(blob).hexdigest(),"command":args,"stdout":proc.stdout,"exit":proc.returncode}
    report["modules"].append(resultRow)
    (result/(stage+"-receipt.json")).write_text(json.dumps(report,indent=2))
    print(module,proc.returncode,proc.stdout,flush=True)
    if proc.returncode: sys.exit(proc.returncode)
    for name in names:
        prefix="A154258."+({"KnownOrder":"Pocklington"}.get(module,module))+"."+name
        pattern=r"'"+re.escape(prefix)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        matches=list(re.finditer(pattern,proc.stdout,re.S))
        assert len(matches)==1,(prefix,proc.stdout)
        body=matches[0].group(1) or ""
        actual={x.strip() for x in body.split(",") if x.strip()}
        assert actual<={"propext","Classical.choice","Quot.sound"},(prefix,actual)
