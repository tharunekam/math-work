"""Build W114's registered development modules and check each named axiom report."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HOME = Path("research/math-fleet/workers/w114")
REQUEST = HOME / "checker/development-request.json"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")

def annotate_lean_failure(label, outputs):
    if not re.fullmatch(r"module-[0-9]+", label):
        return
    header = re.compile(
        r"^([^\r\n]*?\.lean):([0-9]+):([0-9]+):[ \t]+"
        r"(error(?:\([^\r\n)]*\))?|warning(?:\([^\r\n)]*\))?):([^\r\n]*)",
        re.MULTILINE,
    )
    emitted = 0
    for output in outputs:
        data = output.read_text(errors="replace")
        messages = list(header.finditer(data))
        for index, match in enumerate(messages):
            if not match[4].startswith("error"):
                continue
            end = messages[index+1].start() if index+1 < len(messages) else len(data)
            details = data[match.end():end].strip("\r\n").splitlines()[:16]
            first = f"{Path(match[1]).name}:{match[2]}:{match[3]}: {match[4]}:{match[5]}"
            message = "\n".join([first, *details])[:1900]
            escaped = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
            print(f"::error title=Lean compiler {label}::{escaped}", flush=True)
            emitted += 1
            if emitted == 4:
                return

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=["resolve", "check"])
    p.add_argument("workspace", type=Path)
    args = p.parse_args()
    work = args.workspace.resolve()
    worker, formal, upstream, results = [work / d for d in ["evidence", "formal", "submission", "results"]]
    req = json.loads((worker / REQUEST).read_text())
    base = req["upstream_base"]
    assert re.fullmatch(r"[0-9a-f]{40}", base)
    if args.phase == "resolve":
        with open(os.environ["GITHUB_OUTPUT"], "a") as dest:
            dest.write(f"repository=lefttosolve2/open-math-agents\nrevision={base}\n")
        return
    results.mkdir(exist_ok=True)
    receipt = {"mode":"development", "official_verdict":False, "worker_commit":os.environ["GITHUB_SHA"],
               "run_id":os.environ["GITHUB_RUN_ID"], "canonical":base, "formal_conjectures":PIN, "commands":[], "modules":[]}
    report = results / "development-receipt.json"
    def save():
        report.write_text(json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    def run(args, label, cwd=formal):
        start=time.monotonic()
        stdout=results/(label+".stdout")
        stderr=results/(label+".stderr")
        with stdout.open("wb") as a, stderr.open("wb") as b:
            completed=subprocess.run(args,cwd=cwd,stdout=a,stderr=b)
        receipt["commands"].append({"command":args,"cwd":str(cwd),"exit":completed.returncode,
                                   "stdout":stdout.name,"stderr":stderr.name,"elapsed_s":round(time.monotonic()-start,3)})
        save()
        if completed.returncode:
            receipt["exit"]=completed.returncode
            receipt["failed_command"]=label
            save()
            annotate_lean_failure(label, (stdout,stderr))
            raise RuntimeError(label+" failed: "+(stderr.read_text(errors="replace")+stdout.read_text(errors="replace"))[-1700:])
        return stdout.read_text()
    save()
    (results/"request.json").write_bytes((worker/REQUEST).read_bytes())
    assert run(["git","rev-parse","HEAD"],"canonical-head",upstream).strip()==base
    assert run(["git","rev-parse","HEAD"],"formal-head").strip()==PIN
    receipt["lean"]=run(["lean","--version"],"lean").strip()
    libpath = formal / ".lake/build/lib/lean"
    modules=req["modules"]
    assert isinstance(modules,list) and modules
    staged=set()
    names=set()
    for idx,mod in enumerate(modules):
        name=mod["name"]
        assert IDENT.fullmatch(name) and name not in names
        names.add(name)
        rel=Path(mod["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and rel.is_relative_to(HOME) and rel.suffix==".lean"
        original=(worker/rel).read_bytes()
        (results/f"source-{idx}.lean").write_bytes(original)
        assert os.path.commonpath([str((worker/rel).resolve()),str((worker/HOME).resolve())])==str((worker/HOME).resolve())
        source=original.decode()
        for pos,imp in enumerate(re.findall(r"(?m)^\s*import\s+((?:OMAReductions|OMAStatements|FormalConjectures)\.[^\s]+)",source)):
            if imp in staged: continue
            staged.add(imp)
            if imp.startswith(("OMAReductions.","OMAStatements.")):
                lakefile=formal/"lakefile.toml"
                contents=lakefile.read_text()
                for lib in ["OMAReductions","OMAStatements"]:
                    (formal/lib).mkdir(exist_ok=True)
                    if f'name = "{lib}"' not in contents:
                        contents+=f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
                lakefile.write_text(contents)
                run(["lean","--run",str(upstream/"tools/oma_stage.lean"),str(upstream),imp,"--git"],f"stage-{idx}-{pos}")
            run(["lake","build",imp],f"build-{idx}-{pos}")
            # A development cache is saved only after Lake validates the restored artifacts.
            if imp.startswith(("OMAReductions.", "OMAStatements.")):
                (results/"canonical-dependencies-ready.json").write_text(json.dumps({
                    "upstream":base, "formal_conjectures":PIN, "module":imp,
                    "lean":receipt["lean"], "mathlib_manifest_sha256":hashlib.sha256((formal/"lake-manifest.json").read_bytes()).hexdigest(),
                }, indent=2, sort_keys=True)+"\n")
        modpath=Path(*name.split("."))
        fp=(formal/modpath).with_suffix(".lean")
        fp.parent.mkdir(parents=True,exist_ok=True)
        fp.write_bytes(original)
        olean=(libpath/modpath).with_suffix(".olean")
        olean.parent.mkdir(parents=True,exist_ok=True)
        run(["lake","env","lean","-DwarningAsError=true","-o",str(olean),str(fp)],f"module-{idx}")
        theorems=mod.get("axioms",[])
        assert all(IDENT.fullmatch(t) for t in theorems)
        if theorems:
            guards=formal/f"W114Axioms{idx}.lean"
            guards.write_text("import "+name+"\n"+"\n".join("#print axioms "+t for t in theorems)+"\n")
            raw=run(["lake","env","lean",str(guards)],f"axioms-{idx}")
            for theorem in theorems:
                match=re.search(re.escape("'"+theorem+"'")+r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",raw)
                assert match,("missing axiom report",theorem,raw)
                if match[1]: assert set(v.strip() for v in match[1].split(","))<=ALLOWED,("unexpected dependency",theorem,match[1])
        receipt["modules"].append({"name":name,"path":str(rel),"sha256":hashlib.sha256(original).hexdigest(),"checked_declarations":theorems})
        save()
        print(json.dumps({"checked_module":name,"source_sha256":receipt["modules"][-1]["sha256"],
                          "axioms_checked":theorems}),flush=True)
    receipt["exit"]=0
    save()
    if req.get("compare_47"):
        import runpy
        compare = runpy.run_path(str(worker / HOME / "checker/compare47.py"))["compare"]
        compare(work, req["compare_47"])

if __name__=="__main__":
    main()
