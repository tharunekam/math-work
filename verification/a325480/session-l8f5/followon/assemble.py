"""Authenticate all ten seed artifacts, then compile and kernel-replay the exact owned H2 assembly."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from evidence import ALLOWED, REPOSITORY, api, authenticate, copy_modules, download, need, runtime, seed_manifest, sha, sidecars, write_json


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reuse", type=Path)
    cli.add_argument("request", type=Path)
    for name in ("worker", "seeds", "formal", "driver-checkout", "downloads", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    request = json.loads(args.request.read_bytes())
    origin = json.loads(args.reuse.read_bytes())["origin"]
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=True)
    build, raw = work / "build", work / "raw"
    build.mkdir(exist_ok=True)
    raw.mkdir(exist_ok=True)
    summary = {"session": request["session"], "scope": "exact registered owner-seed range H2",
               "complete": False, "official_checked": False, "failure": None, "seed_receipts": {}, "new_records": {},
               "driver_sha256": sha(Path(__file__)), "request_sha256": sha(args.request), "reuse_sha256": sha(args.reuse),
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        head = subprocess.check_output(["git", "-C", str(args.driver_checkout), "rev-parse", "HEAD"], text=True).strip()
        need(head == os.environ.get("GITHUB_SHA"), "Final driver checkout differs from hosted source head")
        summary["driver_checkout_commit"] = head
        run_id, attempt = int(os.environ["GITHUB_RUN_ID"]), int(os.environ["GITHUB_RUN_ATTEMPT"])
        workflow_path = ".github/workflows/a325480-offsets-followon-l8f5.yml"
        workflow_bytes = subprocess.check_output(["git", "-C", str(args.driver_checkout), "show", "HEAD:" + workflow_path])
        workflow_sha = hashlib.sha256(workflow_bytes).hexdigest()
        rt, search, lean, checker = runtime(args.formal, request)
        summary["runtime"] = rt
        write_json(work / "runtime.json", rt)
        metadata_cache = args.downloads / "api"
        artifacts = api(f"/repos/{REPOSITORY}/actions/runs/{run_id}/artifacts?per_page=100", metadata_cache)["artifacts"]
        imported_modules = set()
        for seed in range(25, 35):
            if seed == 25:
                spec = origin
            else:
                artifact_name = f"a325480-adaptive-seed-{seed}-l8f5-{run_id}-{attempt}"
                matches = [a for a in artifacts if a["name"] == artifact_name]
                need(len(matches) == 1, "Missing or ambiguous same-run seed artifact: " + artifact_name)
                artifact = matches[0]
                need(artifact["digest"].startswith("sha256:"), "Same-run artifact lacks a digest")
                spec = {"repository": REPOSITORY, "run_id": run_id, "run_attempt": attempt, "head_sha": head,
                        "artifact_id": artifact["id"], "artifact_name": artifact_name, "artifact_size": artifact["size_in_bytes"],
                        "artifact_sha256": artifact["digest"][7:], "workflow_path": workflow_path,
                        "workflow_sha256": workflow_sha, "job_name": f"Original seed {seed}",
                        "driver_sha256": sha(Path(__file__).with_name("replay.py")), "request_sha256": sha(args.request)}
            extraction = download(spec, args.downloads / f"seed-{seed}", require_completed_run=(seed == 25))
            provenance = work / "provenance" / f"seed-{seed}"
            provenance.mkdir(parents=True, exist_ok=True)
            for name in ("download.json", "source-workflow.yml"):
                shutil.copyfile(args.downloads / f"seed-{seed}" / name, provenance / name)
            manifest = seed_manifest(seed, request, args.worker.resolve(), args.seeds.resolve())
            result, certificate = authenticate(extraction, spec, request, seed, manifest, rt, search)
            modules = set(certificate["module_inventory"])
            copy_modules(result, work, modules)
            imported_modules |= modules
            summary["seed_receipts"][str(seed)] = certificate
            write_json(work / "summary.json", summary)
        need(sum(s["offsets"] for s in summary["seed_receipts"].values()) == 710, "Wrong ten-seed offset total")
        need(sum(s["tree_nodes"] for s in summary["seed_receipts"].values()) == 116589, "Wrong ten-seed node total")
        assembly = request["assembly"]
        source = args.driver_checkout / assembly["path"]
        need(sha(source) == assembly["sha256"], "Owned H2 assembly changed from its reviewed bytes")
        module = assembly["module"]
        need(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module), "Invalid assembly module name")
        (build / (module + ".lean")).write_bytes(source.read_bytes())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *search])), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")

        def verify(name, wanted):
            src, obj = build / (name + ".lean"), build / (name + ".olean")
            need(sha(src) == wanted, "Final compiler input differs")
            imports = re.findall(r"^import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", src.read_text(), re.M)
            direct = {}
            for dep in imports:
                path = build / (dep.replace(".", "/") + ".olean")
                need(path.is_file(), "Unverified final import: " + dep)
                direct[dep] = {"olean_sha256": sha(path), "sidecars": sidecars(path)}
            row = {"module": name, "source_sha256": wanted, "runtime": rt, "direct_imports": direct,
                   "canonical_ancestor": False, "stages": [], "complete": False}
            commands = [("compiler", [lean, "--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true", "-o", obj.name, src.name]),
                        ("kernel", [checker, "-v", name])]
            for label, argv in commands:
                log = raw / (name + "." + label + ".log")
                start, stamp = time.monotonic(), datetime.now(timezone.utc).isoformat()
                with log.open("wb") as output:
                    proc = subprocess.run(argv, cwd=build, env=env, stdout=output, stderr=subprocess.STDOUT)
                text = log.read_text(errors="replace")
                row["stages"].append({"stage": label, "argv": argv, "utc": stamp, "seconds": round(time.monotonic()-start, 3),
                                      "exit_code": proc.returncode, "combined_output_sha256": sha(log), "combined_output": log.name})
                write_json(raw / (name + ".json"), row)
                print(name, label, proc.returncode, row["stages"][-1]["seconds"], flush=True)
                need(proc.returncode == 0 and "sorryAx" not in text, "Final native check failed: " + text[-2000:])
                if label == "kernel":
                    need(text.strip() == "replaying " + name, "Unexpected final independent kernel output")
            with obj.open("rb") as stream:
                need(stream.read(5) == b"olean", "Missing final native object")
            row.update(objects=sidecars(obj), complete=True)
            write_json(raw / (name + ".json"), row)
            summary["new_records"][name] = row

        verify(module, assembly["sha256"])
        audit = "RegisteredH2AuditL8f5"
        text = ("import " + module + "\n\n/-! Exact registered H2 signature and recursive axiom closure. -/\n\n"
                + f"example : {assembly['target']} := {assembly['theorem']}\n"
                + "#check " + assembly["theorem"] + "\n#print axioms " + assembly["theorem"] + "\n")
        (build / (audit + ".lean")).write_text(text)
        verify(audit, sha(build / (audit + ".lean")))
        output = (raw / (audit + ".compiler.log")).read_text()
        reports = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
        need(len(reports) == 1 and reports[0][0] == assembly["theorem"], "Wrong exact H2 axiom report")
        axioms = [a.strip() for a in reports[0][1].split(",") if a.strip()]
        need(set(axioms) <= ALLOWED, "Forbidden axiom in registered H2 proof")
        summary.update(complete=True, theorem=assembly["theorem"], target=assembly["target"], axioms=axioms,
                       assembly_source_sha256=assembly["sha256"], verified_seeds=list(range(25, 35)), offsets=710,
                       tree_nodes=116589, imported_modules=sorted(imported_modules))
    except Exception as error:
        summary["failure"] = str(error)
        raise
    finally:
        write_json(work / "summary.json", summary)
        files = sorted(p for p in work.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
        (work / "SHA256SUMS").write_text("\n".join(sha(p) + "  " + p.relative_to(work).as_posix() for p in files) + "\n")


if __name__ == "__main__":
    main()
