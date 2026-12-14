"""Run the unchanged current stock checker on adammcarter's exact earlier PR.

No source repair, custom cache, weakened checker option, or new filing is made.
The stock checker's own guard, nonce-bound axiom audit, and deadlines decide.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def need(ok, message):
    if not ok:
        raise ValueError(message)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def fingerprint(path):
    need(path.is_file() and not path.is_symlink(), "Missing or symlinked input: " + str(path))
    count = path.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
            g.update(block)
    return {"bytes": count, "git_blob": g.hexdigest(), "sha256": h.hexdigest()}


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def relative(path):
    p = Path(path)
    need(not p.is_absolute() and ".." not in p.parts, "Unsafe relative input path")
    return p


def copy(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("request", type=Path)
    for name in ("upstream", "author", "formal", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    request = json.loads(args.request.read_bytes())
    roots = {name: getattr(args, name).resolve() for name in ("upstream", "author", "formal")}
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=True)
    summary = {"schema": "a325480-pr227235-stock-receipt-v1", "session": request["session"],
               "scope": request["scope"], "pr_url": request["author"]["pr_url"],
               "author": request["author"]["login"], "complete": False, "stock_accepted": False,
               "publication_performed": False, "merge_performed": False, "failure": None,
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               "driver_sha256": fingerprint(Path(__file__).resolve())["sha256"],
               "request_sha256": fingerprint(args.request.resolve())["sha256"],
               "execution_policy": request["execution"]}
    write_json(work / "summary.json", summary)
    all_inputs = request["upstream"]["trusted_files"] + request["canonical"]

    def snapshot():
        found = {}
        for row in all_inputs:
            path = roots["upstream"] / relative(row["path"])
            actual = fingerprint(path)
            need(actual["git_blob"] == row["git_blob"] and actual["bytes"] == row["bytes"],
                 "Current upstream input changed: " + row["path"])
            if "sha256" in row:
                need(actual["sha256"] == row["sha256"], "Canonical source SHA differs: " + row["path"])
            need(git(roots["upstream"], "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                 "Input does not belong to pinned upstream tree: " + row["path"])
            found[row["path"]] = actual
        return found

    def canonical_evidence():
        found = {}
        lib = roots["formal"] / ".lake/build/lib/lean"
        for row in request["canonical"]:
            module = row["module"]
            rel = Path(module.replace(".", "/"))
            staged = roots["formal"] / rel.with_suffix(".lean")
            entry = {"module": module, "source_present": staged.is_file(), "objects": {}}
            if staged.is_file():
                entry["source"] = fingerprint(staged)
                copy(staged, work / "canonical" / rel.with_suffix(".lean"))
            obj = lib / rel.with_suffix(".olean")
            for path in sorted(obj.parent.glob(obj.stem + ".olean*")):
                if path.is_file():
                    entry["objects"][path.name] = fingerprint(path)
                    copy(path, work / "canonical" / path.relative_to(lib))
            trace = lib / rel.with_suffix(".trace")
            if trace.is_file():
                entry["lake_trace"] = fingerprint(trace)
                copy(trace, work / "canonical" / trace.relative_to(lib))
            found[module] = entry
        return found

    try:
        need(request["schema"] == "a325480-pr227235-current-stock-v1", "Wrong verification request")
        checkout = Path(git(args.request.resolve().parent, "rev-parse", "--show-toplevel")).resolve()
        head = git(checkout, "rev-parse", "HEAD")
        need(head == os.environ.get("GITHUB_SHA"), "Harness is not the exact hosted commit")
        summary["driver_checkout_commit"] = head
        provenance = work / "provenance"
        for path in (Path(__file__).resolve(), args.request.resolve(), checkout / relative(request["workflow_path"])):
            rel = path.relative_to(checkout).as_posix()
            committed = subprocess.check_output(["git", "-C", str(checkout), "show", "HEAD:" + rel])
            need(committed == path.read_bytes(), "Executing harness input differs from committed bytes: " + rel)
            copy(path, provenance / path.name)
        summary["workflow_sha256"] = fingerprint(checkout / request["workflow_path"])["sha256"]
        for name, pin in (("upstream", request["upstream"]), ("author", request["author"]), ("formal", request["runtime"])):
            need(git(roots[name], "rev-parse", "HEAD") == pin["commit"], "Wrong checkout: " + name)
            need(not git(roots[name], "diff", "--name-only", "HEAD", "--"), "Modified tracked checkout before stock run: " + name)
        need(git(roots["upstream"], "rev-parse", "HEAD:tools") == request["upstream"]["tools_tree"], "Wrong current tools tree")
        summary["inputs_before"] = snapshot()
        for row in all_inputs:
            copy(roots["upstream"] / row["path"], work / "inputs/upstream" / row["path"])
        source_pin = request["author"]
        source = roots["author"] / relative(source_pin["path"])
        expected_source = {k: source_pin[k] for k in ("bytes", "git_blob", "sha256")}
        need(fingerprint(source) == expected_source, "Original author proof bytes differ")
        need(git(roots["author"], "rev-parse", "HEAD:" + source_pin["path"]) == source_pin["git_blob"], "Wrong author proof Git blob")
        summary["author_source"] = expected_source
        copy(source, work / "inputs/author-proof.lean")
        target = roots["upstream"] / relative(source_pin["path"])
        exists = subprocess.run(["git", "-C", str(roots["upstream"]), "cat-file", "-e", "HEAD:" + source_pin["path"]],
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        need(not exists and not target.exists(), "Target already exists in the pinned stock checkout")
        copy(source, target)
        need(fingerprint(target) == expected_source, "Staged proof is not byte-identical")
        catalog = json.loads((roots["upstream"] / "data/catalog.json").read_bytes())
        runtime_pin = request["runtime"]
        need(catalog["meta"]["upstreamCommit"] == runtime_pin["commit"], "Stock catalog selects another Formal Conjectures revision")
        need((roots["formal"] / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "Wrong original Lean toolchain file")
        package_lock = roots["formal"] / "lake-manifest.json"
        need(fingerprint(package_lock)["sha256"] == runtime_pin["lake_manifest_sha256"], "Wrong genuine package lock")
        packages = json.loads(package_lock.read_bytes())["packages"]
        for package in packages:
            need(git(roots["formal"] / ".lake/packages" / package["name"], "rev-parse", "HEAD") == package["rev"],
                 "Wrong genuine package revision: " + package["name"])
        need(next(p["rev"] for p in packages if p["name"] == "mathlib") == runtime_pin["mathlib_commit"], "Wrong Mathlib pin")
        lean, lake = shutil.which("lean"), shutil.which("lake")
        need(lean and lake, "Exact Lean and Lake must be installed")
        prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
        checker = prefix / "bin/leanchecker"
        version = subprocess.check_output([lean, "--version"], text=True).strip()
        need("version 4.33.1," in version and runtime_pin["lean_commit"] in version, "Wrong compiler identity")
        runtime = {"version": version, "formal_commit": runtime_pin["commit"], "mathlib_commit": runtime_pin["mathlib_commit"],
                   "compiler_sha256": fingerprint(Path(lean))["sha256"], "lake_sha256": fingerprint(Path(lake))["sha256"],
                   "leanchecker_sha256": fingerprint(checker)["sha256"], "lake_manifest_sha256": fingerprint(package_lock)["sha256"],
                   "packages": [{"name": p["name"], "rev": p["rev"]} for p in packages]}
        for key in ("compiler_sha256", "lake_sha256", "leanchecker_sha256", "lake_manifest_sha256"):
            need(runtime[key] == runtime_pin[key], "Wrong official runtime binary/lock digest: " + key)
        summary["runtime"] = runtime
        write_json(work / "runtime.json", runtime)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            copy(roots["formal"] / name, work / "runtime-before" / name)
        for library in ("OMAStatements", "OMAReductions"):
            need(not (roots["formal"] / library).exists()
                 and not (roots["formal"] / ".lake/build/lib/lean" / library).exists(),
                 "Stock runner must build its genuine canonical modules afresh")
        need(not list(roots["formal"].glob("Owner36*.lean"))
             and not list((roots["formal"] / ".lake/build/lib/lean").glob("Owner36*.olean*")),
             "The separate modular research namespace must not enter this stock run")
        for name in ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE", "LEAN_PATH", "LEAN_SYSROOT"):
            need(not os.environ.get(name), "Unexpected inherited stock execution setting: " + name)
        # The stock runner's own OMA_NO_LOCAL_CHECKS restriction is not changed.
        env = dict(os.environ, OMA_FC=str(roots["formal"]))
        stdout, stderr, resources, verdict_path = [work / name for name in
                                                  ("stock.stdout", "stock.stderr", "stock.resources", "verdict.json")]
        command = ["bash", "tools/check.sh", source_pin["path"], str(verdict_path)]
        executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", "3600s", *command]
        stamp, start = datetime.now(timezone.utc).isoformat(), time.monotonic()
        summary["stock_command"] = {"argv": command, "executed_argv": executed, "cwd": str(roots["upstream"]),
                                    "environment": {"OMA_FC": str(roots["formal"]),
                                                    "OMA_NO_LOCAL_CHECKS": os.environ.get("OMA_NO_LOCAL_CHECKS")}, "utc": stamp}
        write_json(work / "summary.json", summary)
        with stdout.open("wb") as out, stderr.open("wb") as err:
            run = subprocess.run(executed, cwd=roots["upstream"], env=env, stdout=out, stderr=err)
        summary["stock_command"].update(exit_code=run.returncode, seconds=round(time.monotonic() - start, 3),
                                         stdout_sha256=fingerprint(stdout)["sha256"], stderr_sha256=fingerprint(stderr)["sha256"],
                                         resources_sha256=fingerprint(resources)["sha256"])
        summary["inputs_after"] = snapshot()
        need(summary["inputs_after"] == summary["inputs_before"], "A trusted stock input changed during the check")
        need(fingerprint(source) == fingerprint(target) == expected_source, "The earlier author's source changed during stock checking")
        summary["canonical_evidence"] = canonical_evidence()
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            copy(roots["formal"] / name, work / "runtime-after" / name)
        need(verdict_path.is_file(), "Unmodified stock checker produced no verdict")
        verdict = json.loads(verdict_path.read_bytes())
        summary["verdict"] = verdict
        summary["verdict_sha256"] = fingerprint(verdict_path)["sha256"]
        need(run.returncode == 0, "Stock checker returned nonzero: " + str(run.returncode))
        expected = request["expected"]
        need(verdict.get("file") == source_pin["path"] and verdict.get("ok") is True and verdict.get("errors") == [],
             "Stock lint verdict has wrong source or errors")
        for key in ("type", "problem", "theorem", "imports", "target", "verdict", "reason"):
            need(verdict.get(key) == expected[key], "Stock target or acceptance differs: " + key)
        text = verdict.get("log", "")
        need("OMA guard: ok" in text and "sorryAx" not in text, "Stock verdict lacks its statement guard or reports an admission")
        reports = re.findall(r"'OMA\.solution'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
        need(len(reports) == 1, "Stock verdict lacks the exact final theorem axiom report")
        axioms = [a.strip() for a in reports[0].split(",") if a.strip()]
        need(set(axioms) <= set(expected["allowed_axioms"]), "Unexpected axiom in final stock report")
        for row in request["canonical"]:
            evidence = summary["canonical_evidence"][row["module"]]
            need(evidence["source_present"] and evidence["source"]["sha256"] == row["sha256"], "Stock-staged canonical source differs")
            primary = row["module"].split(".")[-1] + ".olean"
            need(primary in evidence["objects"], "Stock build omitted canonical native object")
            obj = work / "canonical" / Path(row["module"].replace(".", "/") + ".olean")
            with obj.open("rb") as stream:
                need(stream.read(5) == b"olean", "Canonical native object has wrong format")
        summary.update(complete=True, stock_accepted=True, axioms=axioms,
                       result="Current unmodified stock checker accepted the unchanged earlier author's exact H2 proof")
        print(json.dumps({"stock_accepted": True, "pr_url": summary["pr_url"], "author": summary["author"],
                          "source_sha256": source_pin["sha256"], "verdict": verdict["verdict"], "axioms": axioms}), flush=True)
    except Exception as error:
        summary["failure"] = str(error)
        print("Stock verification did not establish acceptance: " + str(error), flush=True)
    finally:
        write_json(work / "summary.json", summary)
        entries = sorted(p for p in work.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
        (work / "SHA256SUMS").write_text("\n".join(fingerprint(p)["sha256"] + "  " + p.relative_to(work).as_posix()
                                                  for p in entries) + "\n")
    return 0 if summary["stock_accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
