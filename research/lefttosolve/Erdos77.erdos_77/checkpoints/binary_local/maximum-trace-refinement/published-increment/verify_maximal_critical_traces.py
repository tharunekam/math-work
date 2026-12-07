"""Check all maximal critical-trace sources and the complete 17-vertex coloring census."""
from hashlib import sha1,sha256
from pathlib import Path
import io,json,os,re,subprocess,sys,zipfile

HERE=Path.cwd()
STAGE=HERE/"stage"
RESULT=HERE/"results"
FORMAL=HERE/"formal"
ROOT="research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/maximum-trace-refinement/"
SPEC={"RamseyPaleyCriticalCuts":["research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/maximum-trace-refinement/published-increment/RamseyPaleyCriticalCuts.lean",4],"Support":["research/lefttosolve/Erdos77.erdos_77/Support.lean",4],"RamseySplitTrace":["research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/maximum-trace-refinement/published-increment/RamseySplitTrace.lean",2],"RamseyMaximalTrace":["research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/maximum-trace-refinement/published-increment/RamseyMaximalTrace.lean",4]}
ADDED={name:record[1] for name,record in SPEC.items()}

def git(*args):
    return subprocess.check_output(["git","-C",str(HERE/"patch"),*args])

def blob(path):
    data=git("show","HEAD:"+path)
    oid=git("rev-parse","HEAD:"+path).decode().strip()
    assert sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==oid
    return data,oid

def stage():
    STAGE.mkdir(exist_ok=True)
    RESULT.mkdir(exist_ok=True)
    assert git("rev-parse","HEAD").decode().strip()==os.environ["GITHUB_SHA"]
    assert subprocess.check_output(["git","-C",str(FORMAL),"rev-parse","HEAD"]).decode().strip()=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    source={}
    provenance={}
    for name,num in ADDED.items():
        path=SPEC[name][0]
        code,oid=blob(path)
        if name=="RamseyBounds": assert sha256(code).hexdigest()=="355fa2e3893b64436b071f82b222f5b50ab000afcf47703f6ed3fbc2894353f1"
        source[name]=code
        provenance[name]=dict(source_blob=oid)
    modules={}
    visiting=set()
    def visit(name):
        if name in modules: return
        assert name not in visiting
        visiting.add(name)
        code=source[name]
        deps=[x for x in re.findall(r"(?m)^(?:public )?import ([\w.]+)\s*$",code.decode()) if x in source]
        for dep in deps: visit(dep)
        audits=re.findall(r"(?m)^#print axioms ([\w.]+)\s*$",code.decode())
        if name in ADDED: assert len(set(audits))==ADDED[name]
        (STAGE/(name+".lean")).write_bytes(code)
        modules[name]=dict(sha256=sha256(code).hexdigest(),audits=audits,imports=deps,**provenance[name])
        visiting.remove(name)
    for name in source: visit(name)
    assert len(modules)==4 and sum(len(v["audits"]) for v in modules.values())==14
    (RESULT/"sources.json").write_text(json.dumps({"modules":modules},indent=2)+"\n",encoding="utf-8")
    print("Staged 4 dependency-ordered sources and 14 exact audits",flush=True)

def compile_modules():
    frozen = json.loads((RESULT / "sources.json").read_bytes())
    build = RESULT / "olean"
    logs = RESULT / "logs"
    build.mkdir(exist_ok=True)
    logs.mkdir(exist_ok=True)
    lean = os.environ["NATIVE_LEAN"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    lake_path = subprocess.check_output(["lake", "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])"],
                                        cwd=FORMAL, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + lake_path)
    checked = {}
    for name, row in frozen["modules"].items():
        blockers=[d for d in row["imports"] if not checked[d]["accepted"]]
        if blockers:
            checked[name]={"accepted":False,"blocked":blockers}
            print(name,"blocked by",blockers,flush=True)
            continue
        source = STAGE / (name + ".lean")
        obj = build / (name + ".olean")
        assert sha256(source.read_bytes()).hexdigest() == row["sha256"]
        cmd = [lean, "-j1", "-DwarningAsError=true"]
        cmd += ["--json", "--root=" + str(STAGE), "-o", str(obj), str(source)]
        run = subprocess.run(cmd, env=env, cwd=FORMAL, capture_output=True, timeout=1000)
        data = run.stdout + run.stderr
        (logs / (name + ".log")).write_bytes(data)
        audits = {}
        diagnostics = []
        for line in data.decode(errors="replace").splitlines():
            if not line.startswith("{"):
                continue
            message = json.loads(line)
            body = message.get("data", "").strip()
            if message.get("severity") in {"warning", "error"}:
                diagnostics.append(body)
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", body)
            if match:
                audits[match[1]] = [x.strip() for x in match[2].split(",") if x.strip()]
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", body)
            if match:
                audits[match[1]] = []
        okay = (run.returncode == 0 and obj.is_file() and not diagnostics
                and obj.stat().st_size > 64 and obj.read_bytes()[:5] == b"olean" and set(audits) == set(row["audits"])
                and all(set(xs) <= {"propext", "Classical.choice", "Quot.sound"} for xs in audits.values()))
        checked[name] = {"accepted": okay, "command": cmd, "exit": run.returncode, "audits": audits,
                         "diagnostics": diagnostics, "source_sha256": row["sha256"],
                         "stdout_sha256": sha256(data).hexdigest(),
                         "olean_sha256": sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
        receipt = {"lean_version": version, "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
                   "workflow": os.environ["GITHUB_SHA"], "modules": checked, "all_accepted":
                   len(checked) == len(frozen["modules"]) and all(r["accepted"] for r in checked.values())}
        (RESULT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(name, "exit", run.returncode, "audits", len(audits), "accepted", okay, flush=True)
        if not okay:
            print(json.dumps(diagnostics,ensure_ascii=True), flush=True)
    final={"lean_version":version,"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474","formal_conjectures":"9097e2f90e66d2f6244209cb1c07f7120d17ec53","workflow":os.environ["GITHUB_SHA"],"modules":checked,"all_accepted":len(checked)==len(frozen["modules"]) and all(r["accepted"] for r in checked.values())}
    (RESULT/"receipt.json").write_text(json.dumps(final,indent=2)+"\n",encoding="utf-8")
    if not final["all_accepted"]: raise SystemExit(1)

if __name__ == "__main__":
    {"stage": stage, "check": compile_modules}[sys.argv[1]]()
