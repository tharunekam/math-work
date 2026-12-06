"""Check the private prime-47 continuation with its exact finite-43 prerequisite."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT_ID = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1"
PREREQUISITE = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean"
FILES = [PREREQUISITE, "reductions/"+ROOT_ID+".lean"] + [
    "proofs/"+ROOT_ID+".H"+str(n)+".lean" for n in (3,4,2)]


def command(args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, text=True, **kwargs)

def git(repo, *args):
    return command(["git",*args], repo, capture_output=True).stdout.strip()

def aggregate(results, accepted, reason):
    value = {"verdict":"accepted" if accepted else "rejected",
             "reason":reason,"purpose":"prime-47 continuation and exact private prerequisite stock validation"}
    (results/"verdict.json").write_text(json.dumps(value)+"\n")

def stage(workspace):
    canonical = workspace/"canonical"
    source = workspace/"work"/os.environ["WORKER"]
    results = workspace/"results"
    results.mkdir(exist_ok=True)
    if git(canonical,"rev-parse","HEAD") != os.environ["BASE"]:
        raise ValueError("canonical base mismatch")
    if git(workspace/"formal","rev-parse","HEAD") != os.environ["FCPIN"]:
        raise ValueError("Formal Conjectures revision mismatch")
    catalog = json.loads((canonical/"data/catalog.json").read_text())
    if catalog["meta"]["upstreamCommit"] != os.environ["FCPIN"]:
        raise ValueError("canonical catalog toolchain mismatch")
    ancestors = []
    for file in sorted((canonical/"reductions").glob("*.lean")):
        name = file.relative_to(canonical).as_posix()
        blob = git(canonical,"hash-object",str(file))
        if blob != git(canonical,"rev-parse","HEAD:"+name):
            raise ValueError("altered ancestor")
        ancestors.append(blob+" "+name)
    if len(ancestors) != 10:
        raise ValueError("wrong ancestor count")
    (results/"ancestor-blobs.txt").write_text("\n".join(ancestors)+"\n")
    blobs = []
    for name in FILES:
        origin = source/name
        if name == PREREQUISITE:
            origin = source.parent/"fallback"/name
        elif os.environ.get("SHORT_CHILDREN") == "yes" and name.startswith("proofs/"):
            origin = source / "short" / name
        data = origin.read_bytes()
        if len(data)>524288:
            raise ValueError("oversized "+name)
        target = canonical/name
        target.parent.mkdir(exist_ok=True)
        if target.exists():
            raise ValueError("continuation file already exists on pinned canonical base")
        target.write_bytes(data)
        blob = hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
        blobs.append(blob+" "+name)
    (results/"source-blobs.txt").write_text("\n".join(blobs)+"\n")
    git(canonical,"config","user.name","math-fleet Lean checker")
    git(canonical,"config","user.email","github-actions[bot]@users.noreply.github.com")
    git(canonical,"add","--sparse","--",*FILES)
    git(canonical,"diff","--cached","--check")
    changed = git(canonical,"diff","--cached","--name-only").splitlines()
    if set(changed) != set(FILES):
        raise ValueError("unexpected clean submission diff")
    git(canonical,"commit","-qm","Prove three exact sibling arms of the prime-47 continuation")
    for output, args in (("clean-commit.txt",["rev-parse","HEAD"]),
                         ("clean-tree.txt",["rev-parse","HEAD^{tree}"]),
                         ("clean.commit",["cat-file","commit","HEAD"])):
        (results/output).write_text(git(canonical,*args)+"\n")
    (results/"changed-files.txt").write_text("\n".join(changed)+"\n")
    for name in FILES:
        proc = subprocess.run(["python3","-I","tools/lint.py",name,"data/catalog.json"],
                              cwd=canonical,text=True,capture_output=True)
        (results/("lint-"+Path(name).name+".json")).write_text(proc.stdout)
        if proc.returncode:
            print(proc.stdout,flush=True)
            print(proc.stderr,file=sys.stderr,flush=True)
            aggregate(results,False,"a continuation file failed the unmodified linter")
            raise SystemExit(proc.returncode)

def check(workspace):
    results = workspace / "results"
    canonical = workspace / "canonical"
    fallback = Path(__file__).resolve().parents[1] / "fallback"
    sys.path.insert(0, str(fallback))
    from per_file_stock import publish

    accepted = json.loads((fallback / "verification/47618053519-1-product-R1.json").read_text(encoding="utf-8"))
    original = accepted["stock_output"]
    if (original["file"] != PREREQUISITE or original["exit"] != 0 or original["verdict"]["verdict"] != "accepted"
        or accepted["worker_blob"] != "a85f570615805b4f734d39b1c2969d3d8f81d114"
        or git(canonical, "rev-parse", "HEAD:" + PREREQUISITE) != accepted["worker_blob"]):
        raise ValueError("the clean prerequisite is not the exact stock-accepted finite43 reduction")
    env = {key: value for key, value in os.environ.items() if key not in {"GH_TOKEN", "GITHUB_TOKEN"}}
    env["OMA_FC"] = str(workspace / "formal")
    outcomes = [original]
    start = 1
    short = os.environ.get("SHORT_CHILDREN") == "yes"
    if short:
        parent = FILES[1]
        prior = Path(__file__).parent / "verification/47651408452-1-file-1.json"
        if git(workspace / "work", "hash-object", str(prior)) != "6658a48c08af744eb43651ac289d5ce11fb96124":
            raise ValueError("unexpected original prime-47 receipt")
        checked = json.loads(prior.read_text(encoding="utf-8"))
        if (checked["file"] != parent or checked["source_blob"] != git(canonical, "rev-parse", "HEAD:" + parent)
                or checked["canonical"] != os.environ["BASE"] or checked["formal"] != os.environ["FCPIN"]
                or checked["mathlib"] != os.environ["MATHPIN"] or checked["exit"] != 0
                or checked["verdict"].get("verdict") != "accepted"):
            raise ValueError("the prime-47 prerequisite differs from its official stock acceptance")
        outcomes.append({"file": parent, "exit": checked["exit"], "verdict": checked["verdict"]})
        start = 2
    for index, name in enumerate(FILES[start:], start=start):
        relative_source = Path("short", name) if short and name.startswith("proofs/") else Path(name)
        basename = Path(name).name
        verdict = results/("verdict-"+basename+".json")
        args = ["bash","tools/check.sh",name,str(verdict)]
        (results/("command-"+basename+".json")).write_text(json.dumps(
            {"cwd":str(canonical),"env":{"OMA_FC":env["OMA_FC"]},"argv":args},indent=2)+"\n")
        with (results/("stdout-"+basename+".txt")).open("w") as out, \
             (results/("stderr-"+basename+".txt")).open("w") as err:
            proc = subprocess.run(args,cwd=canonical,env=env,text=True,stdout=out,stderr=err)
        (results/("exit-"+basename+".txt")).write_text(str(proc.returncode)+"\n")
        data = json.loads(verdict.read_text()) if verdict.exists() else {"verdict":"fault"}
        outcomes.append({"file":name,"exit":proc.returncode,"verdict":data})
        payload = {
            "file": name, "source_blob": git(canonical, "rev-parse", "HEAD:" + name),
            "source_commit": os.environ["GITHUB_SHA"],
            "source_path": (Path(os.environ["WORKER"]) / relative_source).as_posix(),
            "candidate_commit": git(canonical, "rev-parse", "HEAD"),
            "candidate_tree": git(canonical, "rev-parse", "HEAD^{tree}"),
            "canonical": os.environ["BASE"], "formal": os.environ["FCPIN"], "mathlib": os.environ["MATHPIN"],
            "clean_diff": git(canonical, "diff", "--name-status", "HEAD^", "HEAD"),
            "lean": (results / "lean-version.txt").read_text(encoding="utf-8").strip(),
            "argv": args, "exit": proc.returncode, "verdict": data, "run": os.environ["GITHUB_RUN_ID"],
            "stdout": (results / ("stdout-" + basename + ".txt")).read_text(encoding="utf-8"),
            "stderr": (results / ("stderr-" + basename + ".txt")).read_text(encoding="utf-8"),
            "prerequisite_stock": {"source_blob": accepted["worker_blob"], "run": accepted["run_id"]},
        }
        filename = f"{os.environ['GITHUB_RUN_ID']}-{os.environ['GITHUB_RUN_ATTEMPT']}-file-{index}.json"
        publish(os.environ["WORKER"] + "/verification/" + filename, payload)
        print(json.dumps(outcomes[-1]),flush=True)
        if name.startswith("reductions/") and (proc.returncode or data.get("verdict") != "accepted"):
            break
    (results/"outcomes.json").write_text(json.dumps(outcomes,indent=2)+"\n")
    ok = len(outcomes)==5 and all(x["exit"]==0 and x["verdict"].get("verdict")=="accepted" for x in outcomes)
    aggregate(results,ok,"all five exact Lean files accepted" if ok else "see individual stock verdicts")
    (results/"check.exit").write_text("0\n" if ok else "1\n")
    raise SystemExit(0 if ok else 1)

if __name__ == "__main__":
    action, root = sys.argv[1:]
    {"stage":stage,"check":check}[action](Path(root).resolve())
