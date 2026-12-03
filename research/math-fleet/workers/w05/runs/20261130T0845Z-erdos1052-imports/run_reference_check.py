"""Prepare the ten pinned imports and run the reference snapshot's exact checker."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

REPOSITORY = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/math-fleet/w05"
PREFIX = "research/math-fleet/workers/w05/runs/20261130T0845Z-erdos1052-imports"
WORKFLOW = ".github/workflows/erdos1052-w05-imports.yml"
REFERENCE = "7063d4ba1a1921940fc6edf4ea5ff3d2503629d2"
PROOF_SOURCE = "029cea07ef54ee57d186218c9d3fa8e6bcee3062"
PROOF_SHA256 = "f69d741959ba4cb9386af0314f1d31f924ff803773443a79f3c00b0115e7812b"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def identify(data):
    git_object = b"blob " + str(len(data)).encode() + b"\0" + data
    return {"git_blob": hashlib.sha1(git_object).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True, timeout=30).strip()


def read_tracked(repo, rel, expected=None):
    path = repo / rel
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(repo),
            "Expected a regular tracked input: " + rel)
    data = path.read_bytes()
    entry = identify(data)
    require(git(repo, "rev-parse", "HEAD:" + rel) == entry["git_blob"], "Changed tracked input: " + rel)
    if expected is not None:
        require(entry == expected, "Pinned input mismatch: " + rel)
    return data, entry


def resources(fc):
    entries = {"cpu_count": os.cpu_count(), "disk_free_bytes": shutil.disk_usage(fc).free}
    for path in ("/proc/meminfo", "/sys/fs/cgroup/cpu.max", "/sys/fs/cgroup/memory.max",
                 "/sys/fs/cgroup/memory.current", "/sys/fs/cgroup/memory.events"):
        file = Path(path)
        if file.is_file():
            entries[path] = file.read_text().strip()
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("support", "reference", "source", "fc", "stage", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    support, reference, source, fc, stage, out = (
        getattr(args, n).resolve() for n in ("support", "reference", "source", "fc", "stage", "out"))
    # The workflow makes the artifact directory before attempting any checkout.
    out.mkdir(parents=True, exist_ok=True)
    receipt = {"format": "erdos1052-reference-check-v1", "repository": REPOSITORY,
               "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               "support_head": os.environ.get("GITHUB_SHA"), "candidate_source_head": PROOF_SOURCE,
               "dependency_reference_head": REFERENCE, "candidate_head": None,
               "scope": "Official checker on an isolated reference-input stage",
               "clean_candidate_pr_head_check": False, "publication_or_leaderboard_credit": False,
               "official_checker_attempted": False, "official_checker_accepted": False,
               "internal_checker_limits_seconds": {"lake_build": 1200, "lake_env_lean": 1800},
               "thread_evidence": "Requested environment is recorded per phase. Actual Lean worker count is unmeasured.",
               "started_at": now(), "steps": []}

    def save():
        scratch = out / "EVIDENCE.tmp"
        scratch.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
        scratch.replace(out / "EVIDENCE.json")

    def run(name, argv, cwd, limit, thread_request, env=None, outputs=()):
        command = ["timeout", "--kill-after=15s", str(limit), *map(str, argv)]
        entry = {"name": name, "command": command, "cwd": str(cwd), "outer_timeout_seconds": limit,
                 "requested_LEAN_NUM_THREADS": thread_request, "started_at": now(), "status": "running"}
        receipt["steps"].append(entry)
        save()
        print(json.dumps(entry), flush=True)
        clock = time.monotonic()
        log_path = out / (name + ".log")
        with log_path.open("wb") as log:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
            while True:
                try:
                    code = process.wait(timeout=60)
                    break
                except subprocess.TimeoutExpired:
                    entry["elapsed_seconds"] = round(time.monotonic() - clock, 3)
                    if outputs:
                        entry["visible_import_oleans"] = sum(p.is_file() for p in outputs)
                    save()
                    print(name, entry["elapsed_seconds"], "s", "visible imports",
                          entry.get("visible_import_oleans", "n/a"), flush=True)
        entry.update(exit_code=code, status="finished", finished_at=now(),
                     elapsed_seconds=round(time.monotonic()-clock, 3), log_bytes=log_path.stat().st_size,
                     cumulative_child_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        with log_path.open("rb") as log:
            entry["log_sha256"] = hashlib.file_digest(log, "sha256").hexdigest()
        save()
        print(json.dumps(entry), flush=True)
        if code:
            with log_path.open("rb") as log:
                log.seek(max(0, entry["log_bytes"] - 6000))
                print(log.read().decode(errors="replace"), flush=True)
        return code, log_path

    try:
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and os.environ.get("GITHUB_REF") == BRANCH,
                "This workflow is scoped to the selected fork and worker branch")
        for repo, head in ((support, receipt["support_head"]), (reference, REFERENCE), (source, PROOF_SOURCE)):
            require(git(repo, "rev-parse", "HEAD") == head, "Unexpected project checkout head: " + str(repo))
            origin = git(repo, "remote", "get-url", "origin").rstrip("/").removesuffix(".git").lower()
            require(origin == "https://github.com/" + REPOSITORY, "Wrong project checkout origin")
        require(Path(__file__).resolve() == support / PREFIX / "run_reference_check.py", "Wrong support path")
        support_files = {}
        for rel in (PREFIX + "/run_reference_check.py", PREFIX + "/PINS.json", WORKFLOW):
            _, support_files[rel] = read_tracked(support, rel)
        pins = json.loads((support / PREFIX / "PINS.json").read_text())
        require((pins["repository"], pins["reference_head"], pins["candidate_source_head"]) ==
                (REPOSITORY, REFERENCE, PROOF_SOURCE), "Pin file identifies a different project snapshot")
        srcinfo = {}
        for rel, expected in pins["source_files"].items():
            _, srcinfo[rel] = read_tracked(source, rel, expected)
        proof, identity = read_tracked(source, pins["candidate_source_path"])
        require(identity["sha256"] == PROOF_SHA256 and identity["bytes"] == 433304,
                "Frozen candidate identity changed")
        receipt.update(support_files=support_files, immutable_source_files=srcinfo, proof=identity,
                       checker_provenance_head=pins["checker_provenance_head"], target=pins["target"],
                       expected_module=pins["module"], expected_statement=pins["statement"])
        require(git(fc, "rev-parse", "HEAD") == pins["formal_conjectures"], "Formal-conjectures pin mismatch")
        mathlib = fc / ".lake/packages/mathlib"
        require(git(mathlib, "rev-parse", "HEAD") == pins["mathlib"], "Mathlib pin mismatch")
        runtime_files = {}
        for rel, expected in pins["runtime_files"].items():
            _, runtime_files[rel] = read_tracked(fc, rel, expected)
        require((fc / "lean-toolchain").read_text().strip() == pins["lean_toolchain"], "Wrong Lean toolchain")
        receipt.update(runtime_files_before_preparation=runtime_files, formal_conjectures=pins["formal_conjectures"],
                       mathlib=pins["mathlib"], lean_toolchain=pins["lean_toolchain"], resources_start=resources(fc))
        code, versionlog = run("version", ["lake", "env", "lean", "--version"], fc, 90, None)
        require(code == 0 and "version 4.33.1," in versionlog.read_text()
                and pins["lean_commit"] in versionlog.read_text(), "Lean version mismatch")

        require(len(pins["reduction_modules"]) == 10 and pins["module"] in pins["reduction_modules"],
                "Expected the ten-module import chain")
        expected_paths = {"tools/check.sh", "tools/lint.py", "data/catalog.json", "data/extra.json",
                          "data/extra2.json", "data/extra3.json.gz", *pins["reduction_modules"].values()}
        require(set(pins["reference_files"]) == expected_paths and len(expected_paths) == 16,
                "Incorrect reference staging manifest")
        stage.mkdir(parents=True, exist_ok=False)
        reference_ids = {}
        for rel, expected in pins["reference_files"].items():
            data, reference_ids[rel] = read_tracked(reference, rel, expected)
            target = stage / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        proofrel = "proofs/" + pins["target"] + ".lean"
        proofpath = stage / proofrel
        proofpath.parent.mkdir()
        proofpath.write_bytes(proof)
        receipt.update(reference_inputs=reference_ids, staged_path=proofrel,
                       expected_theorem="OMA.solution", staged_proof=identify(proofpath.read_bytes()))
        expect_lint = {"file": proofrel, "ok": True, "type": "step", "problem": pins["target"],
                       "imports": pins["module"], "target": pins["statement"], "theorem": "OMA.solution"}
        code, lintlog = run("lint", [sys.executable, "-I", "tools/lint.py", proofrel, "data/catalog.json"],
                            stage, 180, None)
        require(code == 0, "Exact-source lint failed")
        lint = json.loads(lintlog.read_text())
        require(all(lint.get(k) == v for k, v in expect_lint.items()) and not lint.get("skipAxiomsOf"),
                "Lint returned different source, theorem, import, or target")
        # Discard only OMA-generated artifacts from the restored *dedicated* build cache.
        # Each ancestor is compiled from its bound source.
        build = fc / ".lake/build"
        cleared = []
        for generated in (build / "lib/lean/OMAReductions", build / "ir/OMAReductions"):
            if generated.exists():
                require(generated.is_dir() and not generated.is_symlink() and
                        generated.resolve().is_relative_to(build.resolve()), "Unexpected cached artifact location")
                shutil.rmtree(generated)
                cleared.append(str(generated))
        imported = fc / "OMAReductions"
        imported.mkdir(exist_ok=True)
        outputs = {}
        for module, rel in pins["reduction_modules"].items():
            expected_name = "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", Path(rel).stem)
            require(module == expected_name, "Unexpected module transform: " + rel)
            destination = fc / (module.replace(".", "/") + ".lean")
            originals = (stage / rel).read_bytes()
            require(not destination.exists() or destination.read_bytes() == originals, "Conflicting imported source")
            destination.write_bytes(originals)
            outputs[module] = build / "lib/lean" / (module.replace(".", "/") + ".olean")
        lakefile = fc / "lakefile.toml"
        original_lakefile = lakefile.read_text()
        if 'name = "OMAReductions"' not in original_lakefile:
            lakefile.write_text(original_lakefile +
                                '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n')
        receipt.update(cleared_dedicated_build_paths=cleared, prepared_lakefile=identify(lakefile.read_bytes()))
        env = {**os.environ, "OMA_FC": str(fc), "LEAN_NUM_THREADS": "1"}
        code, _ = run("prepare-imports", ["lake", "build", pins["module"]], fc, 7200, "1", env,
                      tuple(outputs.values()))
        compiled = {}
        for module, olean in outputs.items():
            if olean.is_file():
                with olean.open("rb") as file:
                    compiled[module] = {"bytes": olean.stat().st_size,
                                        "sha256": hashlib.file_digest(file, "sha256").hexdigest()}
        receipt["compiled_oleans"] = compiled
        save()
        require(code == 0 and len(compiled) == 10, "Standalone import preparation did not finish all ten modules")
        receipt["official_checker_attempted"] = True
        env["LEAN_NUM_THREADS"] = "2"
        verdict_file = out / "verdict.json"
        code, _ = run("official", ["bash", "tools/check.sh", proofrel, verdict_file], stage, 3300, "2", env)
        require(verdict_file.is_file(), "Checker produced no verdict")
        verdict = json.loads(verdict_file.read_text())
        receipt.update(reported_verdict=verdict.get("verdict"), reported_reason=verdict.get("reason"),
                       verdict_sha256=hashlib.sha256(verdict_file.read_bytes()).hexdigest())
        require(identify(proofpath.read_bytes()) == identity, "Staged candidate changed")
        for rel, expected in pins["reference_files"].items():
            require(identify((stage/rel).read_bytes()) == expected, "Checker input changed: " + rel)
        for module, rel in pins["reduction_modules"].items():
            copied = fc / (module.replace(".", "/") + ".lean")
            require(identify(copied.read_bytes()) == reference_ids[rel], "Imported source changed: " + rel)
        require(code == 0 and verdict.get("verdict") == "accepted" and
                all(verdict.get(k) == v for k, v in expect_lint.items()),
                "Official check produced no matching exact accepted verdict")
        require(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                "Checker did not confirm its kernel/axiom audit")
        log = verdict.get("log", "")
        report = re.search(r"'OMA\.solution' depends on axioms: \[([^]]*)\]", log, re.S)
        empty = "'OMA.solution' does not depend on any axioms" in log
        require(report is not None or empty, "Named target axiom report missing from the verdict log")
        axioms = [] if report is None else [s.strip() for s in report.group(1).split(",") if s.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "Unexpected solution axiom")
        receipt.update(official_checker_accepted=True, solution_axioms=axioms, status="accepted_reference_check")
    except BaseException as error:
        receipt.update(status="incomplete_or_rejected", error=str(error))
        raise
    finally:
        receipt["finished_at"] = now()
        receipt["resources_end"] = resources(fc if fc.is_dir() else out)
        save()


if __name__ == "__main__":
    main()
