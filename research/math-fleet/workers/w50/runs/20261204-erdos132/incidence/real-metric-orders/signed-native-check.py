"""Grade independent signed-valuation modules and retain all actual diagnostics."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = sorted((*ROOT.glob("Signed*.lean"), *ROOT.glob("Quadratic*.lean")))
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)\s*$", re.M)
AUDIT = re.compile(r"^\s*#print\s+axioms\s+([\w.']+)\s*$", re.M)
AXIOMS = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
FORBIDDEN = re.compile(r"(?m)\b(?:sorryAx|admitAx)\b|(?:^|:\d+:\d+:\s+)(?:error|warning):")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def command(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def main():
    os.chdir(ROOT)
    manifest = json.loads((ROOT / "signed-external-geometry.json").read_text(encoding="utf-8"))
    checkout = Path(os.environ.get("GITHUB_WORKSPACE", ROOT)) / "quadratic"
    if command("git", "-C", str(checkout), "rev-parse", "HEAD") != manifest["commit"]:
        raise RuntimeError("external geometry checkout differs from its pinned source")
    external = {}
    for name, info in manifest["modules"].items():
        src = checkout / info["path"]
        if command("git", "hash-object", str(src)) != info["blob"]:
            raise RuntimeError(f"unexpected external geometry bytes for {name}")
        dest = ROOT / f"{name}.lean"
        shutil.copyfile(src, dest)
        if sha(src) != sha(dest):
            raise RuntimeError(f"external geometry copy failed for {name}")
        external[name] = dest
    modules = [*MODULES, *external.values()]
    names = {path.stem for path in modules}
    env = os.environ.copy()
    env["LEAN_PATH"] = str(ROOT) + os.pathsep + env.get("LEAN_PATH", "")
    sources = {path.stem: path.read_text(encoding="utf-8") for path in modules}
    imports = {name: sorted(names.intersection(IMPORT.findall(src))) for name, src in sources.items()}
    todo = set(names)
    records = {}
    commit = command("git", "rev-parse", "HEAD")
    version = command("lean", "--version")
    print(version, commit, flush=True)
    upstream = Path(os.environ.get("GITHUB_WORKSPACE", ROOT)) / "upstream"
    official = upstream / "statements" / "erdos-132.lean"
    canonical_name = "OMAStatements.S_erdos_132"
    expected_base = "c65b9385b8be7e1ca05afadda6b70613c6066057"
    canonical = {"module": canonical_name, "base": expected_base, "path": "statements/erdos-132.lean",
                 "status": "failed"}
    if official.is_file() and command("git", "-C", str(upstream), "rev-parse", "HEAD") == expected_base:
        dest = ROOT / "OMAStatements" / "S_erdos_132.lean"
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(official, dest)
        if sha(dest) != sha(official):
            raise RuntimeError("canonical import was altered")
        args = ["lean", "-j1", "-o", "OMAStatements/S_erdos_132.olean", "OMAStatements/S_erdos_132.lean"]
        proc = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True)
        (ROOT / "canonical-input.log").write_text(proc.stdout, encoding="utf-8")
        print(proc.stdout, flush=True)
        canonical.update(status="accepted prerequisite" if proc.returncode == 0 else "failed",
                         source_sha256=sha(official), command=args, exit=proc.returncode)
    else:
        print("Canonical dependency missing or checkout is at a different immutable base.", flush=True)
    while todo:
        ready = sorted(name for name in todo if not (set(imports[name]) & todo))
        if not ready:
            raise RuntimeError(f"cyclic local import graph: {sorted(todo)}")
        for name in ready:
            todo.remove(name)
            path = ROOT / f"{name}.lean"
            obj = ROOT / f"{name}.olean"
            expected = AUDIT.findall(sources[name])
            record = {"source": path.name, "source_sha256": sha(path), "imports": imports[name],
                      "expected_audits": expected}
            records[name] = record
            blockers = [dep for dep in imports[name] if records[dep]["status"] != "accepted"]
            if canonical_name in IMPORT.findall(sources[name]) and canonical["status"] != "accepted prerequisite":
                blockers.append(canonical_name)
            if blockers:
                record.update(status="blocked", blocked_by=blockers)
                print(f"{name} blocked by {', '.join(blockers)}", flush=True)
                continue
            args = ["lean", "-j1", "-o", obj.name, path.name]
            print(" ".join(args), flush=True)
            p = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
            log = p.stdout
            logpath = ROOT / f"{name}.log"
            logpath.write_text(log, encoding="utf-8")
            print(log, flush=True)
            audits = {decl: sorted({x.strip() for x in values.split(",") if x.strip()})
                      for decl, values in AXIOMS.findall(log)}
            unexpected = sorted({a for values in audits.values() for a in values} - ALLOWED_AXIOMS)
            missing = sorted(x for x in expected if x not in audits and
                             not (name in external and sum(a.endswith("." + x) for a in audits) == 1))
            prerequisite_only = name in external and not expected and name in {"QuadProfile", "QuadRelations"}
            accepted = (p.returncode == 0 and not FORBIDDEN.search(log) and not missing
                        and not unexpected and (bool(expected) or prerequisite_only) and obj.is_file())
            record.update(external_source=manifest["modules"].get(name), command=args, exit=p.returncode, log_sha256=sha(logpath), audits=audits,
                          missing_audits=missing, unapproved_axioms=unexpected,
                          status="accepted" if accepted else "failed")
            if accepted:
                record["olean_sha256"] = sha(obj)
    result = {"commit": commit, "lean_version": version, "canonical_prerequisite": canonical, "modules": records,
              "accepted": sorted(n for n,r in records.items() if r["status"] == "accepted"),
              "failed": sorted(n for n,r in records.items() if r["status"] == "failed"),
              "blocked": sorted(n for n,r in records.items() if r["status"] == "blocked")}
    (ROOT / "signed-native-receipt.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(json.dumps({k:result[k] for k in ("accepted","failed","blocked")},indent=2),flush=True)
    return 1 if result["failed"] or result["blocked"] else 0


if __name__ == "__main__":
    sys.exit(main())
