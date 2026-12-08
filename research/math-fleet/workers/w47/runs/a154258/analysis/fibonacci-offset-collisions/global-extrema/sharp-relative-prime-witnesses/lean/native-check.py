import hashlib, json, os, pathlib, re, shutil, subprocess
proof=pathlib.Path("proof")
formal=pathlib.Path("formal")
out=pathlib.Path("result")
out.mkdir(exist_ok=True)
pin=os.environ["SOURCE_PIN"]
def git(cwd): return subprocess.check_output(["git","rev-parse","HEAD"],cwd=cwd,text=True).strip()
assert git(proof)==pin and git(formal)=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert git(formal/".lake/packages/mathlib")=="0df444a360eaa60ab8c11dca51a86af692955474"
modules=["KernelPratt","SharpPrime00","SharpPrime01","SharpPrime02","SharpPrime03","SharpPrime04","SharpPrime05","SharpPrime06","SharpPrime07","SharpPrime08","SharpPrime09","SharpPrime10","SharpPrime11","SharpPrime12","SharpPrime13","SharpPrime14","SharpPrime15","SharpPrime16","SharpPrime17","SharpPrime18","SharpPrime19","SharpPrime20","SharpTable","SharpPair14","SharpPair20","SharpPair26","SharpPair32","SharpPair38","SharpPair44","SharpPair50","SharpPair56","SharpPair62","SharpPair68","SharpPair74","SharpPair80"]
logs=[]
for mod in modules:
    src=(proof/"research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/KernelPratt.lean") if mod=="KernelPratt" else proof/"research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/sharp-relative-prime-witnesses/lean/"/(mod+".lean")
    blob=src.read_bytes()
    assert not re.search(rb'\b(sorry|admit|axiom|native_decide)\b',blob)
    shutil.copyfile(src,formal/(mod+".lean"))
    argv=["lake","env","lean","-DwarningAsError=true","-o",f".lake/build/lib/lean/{mod}.olean",mod+".lean"]
    p=subprocess.run(argv,cwd=formal,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    row={"module":mod,"sha256":hashlib.sha256(blob).hexdigest(),"command":argv,"exit":p.returncode,"stdout":p.stdout}
    logs.append(row)
    receipt={"source":pin,"toolchain":(formal/"lean-toolchain").read_text().strip(),"version":subprocess.check_output(["lean","--version"],cwd=formal,text=True).strip(),"modules":logs}
    (out/"kernel-receipt.json").write_text(json.dumps(receipt,indent=2))
    print(mod,p.returncode,p.stdout[-2000:],flush=True)
    if p.returncode: raise RuntimeError(mod)
    if mod.startswith("SharpPair"):
        name="A154258.SharpPrimes.near_"+mod[len("SharpPair"):]
        lines=[line for line in p.stdout.splitlines() if (name+"'") in line]
        assert len(lines)==1,lines
        if "does not depend on any axioms" not in lines[0]:
            m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",lines[0])
            assert m and {x.strip() for x in m[1].split(",") if x.strip()} <= {"propext","Classical.choice","Quot.sound"},lines
