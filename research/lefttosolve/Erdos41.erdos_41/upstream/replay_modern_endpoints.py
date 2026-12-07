"""Build both original count/rank adapters and audit each theorem in their pinned FC environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

TARGETS = {
    "LastCountThresholdUpstream": [
        "Erdos41.LastCountThreshold." + name for name in
        ["original_inverse", "original_window", "original_window_all", "original_liminf",
         "root_iff_last_positive"]],
    "DirectCubicFrequencyUpstream": [
        "Erdos41.DirectCubicFrequency." + name for name in
        ["bounded_row_eventual", "zero_iff_integer", "zero_iff_last_integers",
         "root_iff_no_cubic_bound", "root_iff_upper_full", "root_iff_diagonal_escape"]],
}
FC_SHA = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_SHA = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_SHA = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FOREIGN = {"Mathlib", "FormalConjectures", "Init", "Lean", "Std", "Batteries"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import[ \t]+([^\s/]+)", re.M)

def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def git(cwd, *args):
    return subprocess.check_output(["git", "-C", str(cwd), *args], text=True).strip()

def audit(stdout, name):
    clean = "'" + name + "' does not depend on any axioms" in stdout
    hit = re.search(re.escape("'" + name + "'") + r"\s+depends on axioms:\s*\[([^\]]*)\]", stdout)
    values = [x.strip() for x in hit[1].split(",") if x.strip()] if hit else []
    return {"printed": bool(hit or clean), "axioms": values}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path)
    parser.add_argument("formal", type=Path)
    parser.add_argument("stage", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("compiler")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--changed", action="append", default=None, help="Use a specific changed repository path for a scope preflight.")
    args = parser.parse_args()
    work, formal, stage, output = (p.resolve() for p in [args.work, args.formal, args.stage, args.output])
    source = work / "research/lefttosolve/Erdos41.erdos_41"
    modules = {}
    for path in sorted(source.rglob("*.lean"), key=lambda p: (len(p.parts), str(p))):
        modules.setdefault(path.stem, path)
    graph, order = {}, []
    def visit(name):
        if name in graph:
            return
        graph[name] = [i for i in IMPORT.findall(modules[name].read_text())
                       if i.split(".")[0] not in FOREIGN]
        for dep in graph[name]:
            visit(dep)
        order.append(name)
    manifest = source / "upstream/modern-extra-targets.json"
    additional = json.loads(manifest.read_text()) if manifest.is_file() else {}
    targets = {**TARGETS, **additional}
    for n in targets:
        visit(n)

    def dependencies(n):
        seen, todo = set(), [n]
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo.extend(graph[m])
        return seen

    changed = set(args.changed or ())
    if args.changed is None and os.environ.get("GITHUB_EVENT_PATH"):
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        for older in (event.get("before"), "HEAD^"):
            if older:
                result = subprocess.run(["git", "-C", str(work), "diff", "--name-only", older, "HEAD"],
                                        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
                if result.returncode == 0:
                    changed.update(result.stdout.splitlines())
                    break
        for commit in event.get("commits", []):
            changed.update(commit.get("added", []))
            changed.update(commit.get("modified", []))
    selected = set(additional) if str(manifest.relative_to(work)) in changed else set()
    for n in targets:
        if any(str(modules[d].relative_to(work)) in changed for d in dependencies(n)):
            selected.add(n)
    if not selected:
        selected = set(targets)
    targets = {n: targets[n] for n in targets if n in selected}
    wanted = set().union(*(dependencies(n) for n in targets))
    order = [n for n in order if n in wanted]
    print("Exact modern dependency closure:", len(order), "modules.", flush=True)
    for n in targets:
        print(n, sha(modules[n]), len(targets[n]), "declarations", flush=True)
    if args.plan:
        return 0
    stage.mkdir(parents=True, exist_ok=True)
    output.parent.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([args.compiler, "--version"], text=True).strip()
    if "4.33.1" not in version or LEAN_SHA not in version:
        raise ValueError("Unexpected compiler: " + version)
    if git(formal, "rev-parse", "HEAD") != FC_SHA or git(formal/".lake/packages/mathlib", "rev-parse", "HEAD") != MATHLIB_SHA:
        raise ValueError("FormalConjectures or Mathlib checkout does not match the pinned original.")
    env = dict(os.environ, LEAN_PATH=str(stage) + os.pathsep + os.environ["LEAN_PATH"])
    report = {"source":git(work,"rev-parse","HEAD"),"formalConjectures":FC_SHA,"mathlib":MATHLIB_SHA,
              "lean":version,"targets":targets,"cwd":str(stage),"modules":{}}
    def save():
        temporary = output.with_suffix(".tmp")
        temporary.write_text(json.dumps(report, indent=2)+"\n")
        temporary.replace(output)
    def run(cmd):
        return subprocess.run(cmd, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for name in order:
        source_path = modules[name]
        entry = {"path":str(source_path.relative_to(work)),"sha256":sha(source_path),
                 "gitBlob":git(work,"hash-object",str(source_path)),"pass":False}
        report["modules"][name] = entry
        blocked = [d for d in graph[name] if not report["modules"][d]["pass"]]
        if blocked:
            entry["dependencyFailures"]=blocked
            print(name, "blocked by", blocked, flush=True)
            save()
            continue
        src, obj = stage/(name+".lean"), stage/(name+".olean")
        shutil.copyfile(source_path, src)
        obj.unlink(missing_ok=True)
        cmd = [args.compiler,"-j1","-DwarningAsError=true","-Dexponentiation.threshold=262144",
               "-o",obj.name,src.name]
        start = time.monotonic()
        p = run(cmd)
        output_size = obj.stat().st_size if obj.is_file() else 0
        values = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", p.stdout)
        axioms = {x.strip() for vs in values for x in vs.split(",") if x.strip()}
        passed = p.returncode == 0 and output_size > 0 and axioms <= ALLOWED and "sorryAx" not in p.stdout
        entry.update({"command":cmd,"exit":p.returncode,"stdout":p.stdout,"objectBytes":output_size,
                      "seconds":round(time.monotonic()-start,3),"pass":passed})
        if passed:
            entry["objectSHA256"]=sha(obj)
        print(name, "PASS" if passed else "FAIL", p.stdout, flush=True)
        if passed and name in targets:
            probe = stage/("Signature"+name+".lean")
            probe.write_text("module\nprelude\npublic import "+name+"\n\n"+
                             "\n".join("#check @"+d+"\n#print axioms "+d for d in targets[name])+"\n")
            cmd = [args.compiler,"-j1","-DwarningAsError=true",probe.name]
            p = run(cmd)
            declarations = {d:audit(p.stdout,d) for d in targets[name]}
            entry.update({"signatureCommand":cmd,"signatureExit":p.returncode,
                          "elaboratedTypesAndAxioms":p.stdout,"declarations":declarations})
            entry["pass"] = p.returncode == 0 and all(a["printed"] and set(a["axioms"]) <= ALLOWED
                                                      for a in declarations.values())
            print("Signature replay",name,entry["pass"],p.stdout,flush=True)
        save()
    return int(not all(report["modules"][n]["pass"] for n in targets))

if __name__ == "__main__":
    raise SystemExit(main())
