"""Run the official checker and the standalone research audit on native Windows."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import time

ROOT = Path.cwd()
RESULT = ROOT / "results"
RESULT.mkdir(exist_ok=True)
HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "manifest.json").read_bytes())
FORMAL = ROOT / "formal"
CLEAN = ROOT / "canonical"
SRC = ROOT / "sources/research/math-fleet/workers/w9061593/runs/erdos138-regularity/lean"
LOADER = ROOT / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"


def command(args, cwd=None, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True, encoding="utf-8").strip()


def git(root, *args):
    return command(["git", "-C", str(root), *args])


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def save(name, content):
    (RESULT / name).write_text(json.dumps(content, indent=2) + "\n", encoding="utf-8")


def logged(args, cwd, outfile, timeout):
    t = time.monotonic()
    with (RESULT / outfile).open("wb") as stream:
        p = subprocess.run(args, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
    print(outfile, "exit", p.returncode, "seconds", round(time.monotonic()-t, 1), flush=True)
    if p.returncode:
        print((RESULT / outfile).read_text(encoding="utf-8", errors="replace")[-12000:], flush=True)
    return p.returncode


def prepare():
    assert git(FORMAL, "rev-parse", "HEAD") == LOCK["formal"]
    assert blob(LOADER.read_bytes()) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    api = runpy.run_path(str(LOADER))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    version = command([lean, "--version"])
    assert "4.33.1" in version and LOCK["kernel"] in version
    print(version, flush=True)
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    lake = lean.parent / "lake.exe"
    for attempt in range(3):
        if not logged([lake, "exe", "cache", "get"], FORMAL, "cache.log", 1600):
            break
    else:
        raise ValueError("cannot restore pinned formal dependency cache")
    packages = json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]
    pins = {p["name"]:p["rev"] for p in packages if p["type"] == "git"}
    for name, rev in pins.items():
        assert git(FORMAL / ".lake/packages" / name, "rev-parse", "HEAD") == rev, name
    assert pins["mathlib"] == LOCK["mathlib"]
    save("platform.json", {"lean":version,"formal":LOCK["formal"],"packages":pins,"binary":api["ASSET"]})
    with Path(os.environ["GITHUB_ENV"]).open("a",encoding="utf-8") as f:
        print("E138_WIN_BIN=" + str(lean.parent),file=f)


def geometry():
    binpath=Path(os.environ["E138_WIN_BIN"])
    env={**os.environ,"PATH": str(binpath)+os.pathsep+os.environ["PATH"]}
    assert git(ROOT / "sources", "rev-parse", "HEAD") == LOCK["source"]
    default=command([binpath/"lake.exe","env",sys.executable,"-I","-c","import os; print(os.environ['LEAN_PATH'])"], FORMAL, env)
    objs=RESULT/"modules"
    objs.mkdir(exist_ok=True)
    env["LEAN_PATH"]=os.pathsep.join([str(objs),*(str((FORMAL/x).resolve()) for x in default.split(os.pathsep) if x)])
    completed=set()
    failures=[]
    for row in LOCK["geometry"]:
        name=row["name"]
        source=(SRC / (name+".lean")).read_bytes()
        assert blob(source)==row["blob"]
        imports=[s.split()[1] for s in source.decode().splitlines() if s.startswith("import ")]
        if any(i != "Mathlib" and not i.startswith("Mathlib.") and i not in completed for i in imports):
            failures.append(name)
            print("Dependency unavailable:",name,flush=True)
            continue
        suffix="\nset_option pp.fullNames true\n"+"".join("#print axioms "+d+"\n" for d in row["audits"])
        (RESULT/(name+".lean")).write_bytes(source+suffix.encode())
        args=[str(binpath/"lean.exe"),"-j2","--root=.","-DwarningAsError=true","-DautoImplicit=false","-o",str(objs/(name+".olean")),name+".lean"]
        proc=subprocess.run(args,cwd=RESULT,env=env,capture_output=True,text=True,encoding="utf-8",timeout=1100)
        print(name,proc.returncode,proc.stdout,proc.stderr,flush=True)
        ok=proc.returncode==0
        marks={}
        for d in row["audits"]:
            m=re.search("'"+re.escape(d)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",proc.stdout)
            marks[d]=None if not m else sorted(x.strip() for x in (m.group(1) or "").split(",") if x.strip())
            ok=ok and marks[d] is not None and set(marks[d])<={"propext","Classical.choice","Quot.sound"}
        save(name+"-receipt.json",dict(row,source=LOCK["source"],platform=LOCK["kernel"],command=args,
            stdout=proc.stdout,stderr=proc.stderr,exit=proc.returncode,axioms=marks,accepted=bool(ok)))
        if ok:
            completed.add(name)
        else:
            failures.append(name)
    print("Accepted:",sorted(completed),"failed or skipped:",failures,flush=True)
    if failures: raise ValueError("module check incomplete")


def prepare_stock():
    binpath=Path(os.environ["E138_WIN_BIN"])
    os.environ["PATH"]=str(binpath)+os.pathsep+os.environ["PATH"]
    assert git(CLEAN,"rev-parse","HEAD")==LOCK["clean_commit"]
    assert git(CLEAN,"rev-parse","HEAD^{tree}")==LOCK["clean_tree"]
    assert git(CLEAN,"rev-parse","HEAD:tools/check.sh")=="811104a5e4640936c6756b6af84cebb84c13f9bc"
    assert not git(CLEAN,"status","--porcelain")
    assert json.loads((CLEAN/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"]==LOCK["formal"]
    assert git(CLEAN,"rev-parse","HEAD:reductions/Erdos138.erdos_138.variants.upper.R2.lean")=="f6d591ff53fe0549f56226298e4c16884b015b44"
    modules=set()
    for row in LOCK["proofs"]:
        path=row["path"]
        source=(CLEAN/path).read_bytes()
        assert blob(source)==row["git_blob"] and sha256(source).hexdigest()==row["sha256"]
        lint = json.loads(command([sys.executable,"-X","utf8","-I","tools/lint.py",path,"data/catalog.json"],CLEAN))
        assert lint["ok"] and lint["imports"]
        save(Path(path).stem+"-lint.json",lint)
        modules.add(lint["imports"])
    save("manifest.json",LOCK)
    # Match the stock fallback, materializing only actual, hash-checked reductions.
    lib="OMAReductions"
    target=FORMAL/lib
    target.mkdir(exist_ok=True)
    for source in (CLEAN/"reductions").glob("*.lean"):
        assert blob(source.read_bytes())==git(CLEAN,"rev-parse","HEAD:reductions/"+source.name)
        module="R_"+re.sub(r"[^A-Za-z0-9]","_",source.stem)
        (target/(module+".lean")).write_bytes(source.read_bytes())
    config=FORMAL/"lakefile.toml"
    with config.open("a",encoding="utf-8",newline="\n") as f:
        print('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }',file=f)
    for module in sorted(modules):
        rc=logged([binpath/"lake.exe","build",module],FORMAL,"prereq-"+module+".log",2500)
        if rc: raise ValueError("canonical prerequisite failed: "+module)
    (RESULT/"paths.txt").write_bytes(("\n".join(row["path"] for row in LOCK["proofs"])+"\n").encode())


if __name__=="__main__":
    {"prepare":prepare,"geometry":geometry,"stock-base":prepare_stock}[sys.argv[1]]()
