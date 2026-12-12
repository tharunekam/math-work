"""Replay immutable A325480 dictionaries, original offset results, and optional seed assembly.

Canonical ancestors retain their exact upstream bytes and default diagnostics.
New support, dictionary, result, assembly, and audit modules are strict and get
an independent leanchecker replay. This is research verification, not a stock
OMA acceptance receipt.
"""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COMMIT = re.compile(r"[0-9a-f]{40}\Z")
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*\Z")

# This focused driver retains the old proof-input request unchanged.  Only the
# explicitly authenticated fourteen-module prefix may carry the old 12 GB cap.
BASE = Path(__file__).resolve().parent.parent
REQUEST_SHA256 = "4f9ba930811c0401241b508cbcca1cb1f9c2c39f1e4ff5bad690410dfea0edaa"
PINNED_BASE_CODE = {
    "request.json": REQUEST_SHA256,
    "partial3-reuse.json": "5b2a6d29c18c7d2d5d83675ed7a27c5b08d9023c695174a0c2fe5a6df6df13a7",
    "prepare_partial3_reuse.py": "d8c39d35eb89662e60d228c01eefcc8888a89522692064376120b8779276e772",
    "prepare_partial_reuse.py": "b14d441656ff1e74e3f0f3bdbfc3af34b00f44e051e6225b8512fe9ac1dda093",
    "followon/evidence.py": "214576ba3216daa49fc396cdff3af9e81b43a845c9598b6c3f50637e1f5cec80",
}


def need(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(path, data):
    Path(path).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def relative(path):
    p = Path(path)
    need(not p.is_absolute() and ".." not in p.parts, "Unsafe input path")
    return p


def member_bytes(path, member):
    with tarfile.open(path, "r:gz") as source:
        matches = [m for m in source.getmembers() if m.name == member and m.isfile()]
        need(len(matches) == 1, "Archive member missing or repeated: " + member)
        return source.extractfile(matches[0]).read()


def objects(path):
    # Retain all Lean 4.33.1 object sidecars, not only the public .olean.
    return {p.name: digest(p) for p in sorted(path.parent.glob(path.stem + ".olean*")) if p.is_file()}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("request", type=Path)
    for name in ("canonical", "worker", "seeds", "formal", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    cli.add_argument("--seed", type=int, help="Override the requested seed for a reviewed follow-on")
    cli.add_argument("--all-groups", action="store_true")
    cli.add_argument("--resume", action="store_true", help="Validate and reuse this driver's completed local objects")
    cli.add_argument("--require-partial3-reuse", action="store_true", help="Require the exact fourteen-module v2 failed-prefix certificate")
    args = cli.parse_args()
    request = json.loads(args.request.read_bytes())
    work = args.output.resolve()
    build, raw = work / "build", work / "raw"
    build.mkdir(parents=True, exist_ok=True)
    raw.mkdir(exist_ok=True)
    roots = {name: getattr(args, name).resolve() for name in ("canonical", "worker", "seeds", "formal")}
    summary = {"session": request["session"], "scope": "original adaptive offset replay",
               "official_checked": False, "complete": False, "request_sha256": digest(args.request),
               "driver_sha256": digest(Path(__file__)),
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               "source_revisions": request["revisions"], "records": {}, "failure": None}
    summary["reused_modules"] = []
    partial_required = set()
    prefix_inventory = {}
    summary["resource_policy"] = {
        "schema": "a325480-seed25-resource24-v1",
        "fresh_compiler_memory_megabytes": 24000,
        "authenticated_prefix_compiler_memory_megabytes": 12000,
        "fresh_command_timeout_seconds": 1800,
        "fresh_command_kill_grace_seconds": 30,
        "prefix_schema": "a325480-authenticated-failed-prefix-v2",
        "fresh_modules_reused": False,
    }
    write_json(work / "summary.json", summary)
    try:
        summary["driver_checkout_commit"] = git(args.request.resolve().parent, "rev-parse", "HEAD")
        roots["owned"] = Path(git(args.request.resolve().parent, "rev-parse", "--show-toplevel")).resolve()
        need(Path(__file__).resolve().is_relative_to(roots["owned"]), "Driver and request are in different checkouts")
        if os.environ.get("GITHUB_SHA"):
            need(summary["driver_checkout_commit"] == os.environ["GITHUB_SHA"], "Driver checkout differs from hosted head")
        need(args.all_groups and args.resume and args.require_partial3_reuse,
             "This focused run requires all groups and the authenticated v2 prefix")
        need(args.seed in (None, 25) and request["seed"] == 25, "Resource24 scope is seed25 only")
        need(args.request.resolve() == BASE / "request.json" and digest(args.request) == REQUEST_SHA256,
             "The original proof-input request must remain unchanged at its base path")
        for rel, wanted in PINNED_BASE_CODE.items():
            file = BASE / rel
            need(digest(file) == wanted, "Reviewed base input or authenticator changed: " + rel)
            tracked = subprocess.check_output(["git", "-C", str(roots["owned"]), "show",
                                               "HEAD:" + file.relative_to(roots["owned"]).as_posix()])
            need(tracked == file.read_bytes(), "Base input is not the committed source: " + rel)
        driver_relative = Path(__file__).resolve().relative_to(roots["owned"]).as_posix()
        need(subprocess.check_output(["git", "-C", str(roots["owned"]), "show", "HEAD:" + driver_relative])
             == Path(__file__).read_bytes(), "Executing driver differs from the hosted commit")
        need(Path("/usr/bin/time").is_file(), "Resource recorder is unavailable")
        pins = json.loads((BASE / "partial3-reuse.json").read_bytes())
        certificate = work / "partial3-reuse-certificate.json"
        need(certificate.is_file(), "Authenticated v2 failed-prefix certificate is missing")
        reuse = json.loads(certificate.read_bytes())
        partial_required = {row["module"] for row in request["dependencies"]} | {"Owner36Adaptive25G00Data"}
        need(len(partial_required) == 14 and pins["expected_complete_modules"] == sorted(partial_required),
             "Unexpected fourteen-module reuse boundary")
        need(reuse.get("schema") == "a325480-authenticated-failed-prefix-v2"
             and reuse.get("prefix_authenticated") is True and reuse.get("source_run_complete") is False
             and reuse.get("complete_seed") is False and reuse.get("official_checked") is False
             and reuse.get("source_run_conclusion") == "failure"
             and reuse.get("excluded_failed_module") == "Owner36Adaptive25G00Result"
             and reuse.get("failed_compiler_log_sha256") == pins["failed_compiler_log_sha256"]
             and reuse.get("original_commands_and_logs_preserved") is True,
             "The old failed prefix was promoted or wrongly scoped")
        need(reuse.get("origin") == pins["origin"] and reuse.get("preserved_prior_lineage") == pins["lineage"]
             and reuse.get("partial_pins_sha256") == PINNED_BASE_CODE["partial3-reuse.json"]
             and reuse.get("authenticator_sha256") == PINNED_BASE_CODE["prepare_partial3_reuse.py"]
             and reuse.get("shared_code_sha256") == {rel: PINNED_BASE_CODE[rel] for rel in
                                                     ("prepare_partial_reuse.py", "followon/evidence.py")}
             and reuse.get("request_sha256") == REQUEST_SHA256
             and reuse.get("driver_checkout_commit") == summary["driver_checkout_commit"],
             "Wrong authenticated prefix source, lineage, code, request, or hosted head")
        need(reuse.get("copied_modules") == sorted(partial_required)
             and set(reuse.get("module_inventory", {})) == partial_required,
             "Missing, repeated, or extra prefix inventory")
        prefix_inventory = reuse["module_inventory"]
        old_summary_path = work / "provenance/failed-seed25-prefix-v2/failed-summary.json"
        need(digest(old_summary_path) == reuse["source_summary_sha256"], "Authenticated source summary changed")
        old_summary = json.loads(old_summary_path.read_bytes())
        need(old_summary["complete"] is False and old_summary["official_checked"] is False
             and old_summary["all_groups"] is False and old_summary["seed"] == 25 and old_summary["groups"] == [0]
             and old_summary["github_sha"] == pins["origin"]["head_sha"]
             and int(old_summary["github_run_id"]) == pins["origin"]["run_id"]
             and int(old_summary["github_run_attempt"]) == pins["origin"]["run_attempt"]
             and old_summary["driver_sha256"] == pins["origin"]["driver_sha256"]
             and old_summary["request_sha256"] == REQUEST_SHA256
             and set(old_summary["records"]) == partial_required,
             "Retained source run has the wrong failed identity or completed inventory")
        for module in partial_required:
            receipt = raw / (module + ".json")
            need(digest(receipt) == prefix_inventory[module]["receipt_sha256"]
                 and json.loads(receipt.read_bytes()) == old_summary["records"][module],
                 "Original prefix receipt bytes changed: " + module)
        initial_objects = {p.relative_to(build).as_posix()[:-6].replace("/", ".") for p in build.rglob("*.olean")}
        need(initial_objects == partial_required, "Unexpected native objects before this fresh full-seed run")
        summary["partial3_reuse_certificate_sha256"] = digest(certificate)
        summary["resource_policy"]["authenticated_prefix_modules"] = sorted(partial_required)
        for name, commit in request["revisions"].items():
            need(COMMIT.fullmatch(commit), "Unpinned checkout " + name)
            need(git(roots[name], "rev-parse", "HEAD") == commit, "Checkout differs: " + name)
            need(not git(roots[name], "diff", "--name-only", "HEAD", "--"), "Modified checkout " + name)
        manifest = json.loads((roots["formal"] / "lake-manifest.json").read_bytes())
        for package in manifest["packages"]:
            need(git(roots["formal"] / ".lake/packages" / package["name"], "rev-parse", "HEAD") == package["rev"],
                 "Runtime package revision differs: " + package["name"])
        need(next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") == request["mathlib_commit"], "Wrong Mathlib")
        lean = shutil.which("lean")
        need(lean is not None, "Lean is unavailable")
        prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
        checker = prefix / "bin/leanchecker"
        need(checker.is_file(), "Matching independent kernel checker is unavailable")
        version = subprocess.check_output([lean, "--version"], text=True).strip()
        need("version 4.33.1," in version and request["lean_commit"] in version, "Wrong compiler")
        search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=roots["formal"], text=True).strip()
        paths = [build] + [(roots["formal"] / p).resolve() for p in search.split(os.pathsep) if p] + [prefix / "lib/lean"]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
        runtime = {"version": version, "compiler_sha256": digest(lean), "leanchecker_sha256": digest(checker),
                   "formal_commit": request["revisions"]["formal"], "lake_manifest_sha256": digest(roots["formal"] / "lake-manifest.json"),
                   "mathlib_commit": request["mathlib_commit"]}
        write_json(work / "runtime.json", runtime)
        summary["runtime"] = runtime
        need(reuse.get("fresh_runtime") == runtime and old_summary["runtime"] == runtime,
             "Authenticated prefix runtime differs from the genuine current compiler and dependencies")
        expected, canonical = {}, set()

        def stage(module, data, wanted, metadata):
            need(MODULE.fullmatch(module), "Unsafe Lean module")
            need(hashlib.sha256(data).hexdigest() == wanted, "Source SHA-256 differs: " + module)
            need(module not in expected, "Duplicate source module: " + module)
            path = build / (module.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            expected[module] = {"source_sha256": wanted, **metadata}

        for row in request["dependencies"]:
            file = roots[row["checkout"]] / relative(row["path"])
            if "archive_sha256" in row:
                need(digest(file) == row["archive_sha256"], "Dependency archive differs")
                data = member_bytes(file, row["member"])
            else:
                data = file.read_bytes()
            if row["checkout"] == "owned":
                need(row["module"] == "Owner36LookupBlocks" and row["path"] == "lemmas/A325480L8f5/Owner36LookupBlocks.lean",
                     "Unexpected owned support module")
                need(not git(roots["owned"], "diff", "--name-only", "HEAD", "--", row["path"]), "Modified owned support source")
                need(git(roots["owned"], "rev-parse", "HEAD:" + row["path"]) == row["git_blob"], "Owned source is not in the driver commit")
                original = row["original_source"]
                need(original["checkout"] == "worker" and original["module"] == row["module"], "Unexpected original support identity")
                before = (roots["worker"] / relative(original["path"])).read_bytes()
                need(hashlib.sha256(before).hexdigest() == original["sha256"], "Original support provenance changed")
                need(hashlib.sha1(b"blob " + str(len(before)).encode() + b"\0" + before).hexdigest() == original["git_blob"],
                     "Original support Git blob differs")
                # Validate a committed derivative; never rewrite source from an external patch.
                need(before.count(b"j<mid") == 1 and data == before.replace(b"j<mid", b"j < mid"),
                     "Owned source differs beyond the reviewed two-space notation repair")
            if "git_blob" in row:
                actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
                need(actual == row["git_blob"], "Canonical blob mismatch")
            stage(row["module"], data, row["sha256"], {"origin": row})
            if row.get("canonical"):
                canonical.add(row["module"])

        seed = args.seed if args.seed is not None else request["seed"]
        need(25 <= seed <= 34, "Seed outside owned scope")
        if seed == 25:
            seed_base = roots["worker"] / relative(request["seed25_prefix"])
            wanted_manifest = request["seed25_manifest_sha256"]
            wanted_archive = request["seed25_archive_sha256"]
        else:
            pins_file = roots["seeds"] / relative(request["nine_prefix"]) / "nine-pins.json"
            need(digest(pins_file) == request["nine_pins_sha256"], "Nine-seed pins differ")
            seed_pin = next(p for p in json.loads(pins_file.read_bytes())["seeds"] if p["seed"] == seed)
            seed_base = pins_file.parent / ("seed-" + str(seed))
            wanted_manifest, wanted_archive = seed_pin["manifest_sha256"], seed_pin["canonical_gzip_sha256"]
        description = seed_base / f"adaptive-seed-{seed}.json"
        archive = seed_base / f"adaptive-seed-{seed}.tar.gz"
        need(digest(description) == wanted_manifest and digest(archive) == wanted_archive, "Seed inputs differ")
        seed_info = json.loads(description.read_bytes())
        need(seed_info["seed"] == seed and seed_info["archive_sha256"] == wanted_archive, "Inconsistent seed manifest")
        position = 0
        for group in seed_info["groups"]:
            need(group["lo"] == position < group["hi"] <= 71, "Offset coverage is not an exact partition")
            position = group["hi"]
        need(position == 71 and sum(g["nodes"] for g in seed_info["groups"]) == seed_info["nodes"], "Wrong total coverage")
        with tarfile.open(archive, "r:gz") as src:
            seen = set()
            for member in src:
                if not member.isfile():
                    continue
                need(re.fullmatch(r"Owner36[A-Za-z0-9_]+\.lean", member.name), "Unexpected seed archive member")
                name = member.name[:-5]
                need(name in seed_info["modules"] and name not in seen, "Repeated or unmanifested seed module")
                stage(name, src.extractfile(member).read(), seed_info["modules"][name], {"seed_archive_sha256": wanted_archive})
                seen.add(name)
            need(seen == set(seed_info["modules"]), "Incomplete seed archive")
        groups = seed_info["groups"]
        indices = list(range(len(groups))) if args.all_groups or request["groups"] == "all" else request["groups"]
        need(indices and len(indices) == len(set(indices)) and all(0 <= i < len(groups) for i in indices), "Invalid pilot groups")
        summary.update(seed=seed, groups=indices, all_groups=len(indices) == len(groups), offsets=sum(groups[i]["hi"]-groups[i]["lo"] for i in indices),
                       tree_nodes=sum(groups[i]["nodes"] for i in indices), staged_sources=expected)
        write_json(work / "sources.json", expected)
        for module in partial_required:
            original = prefix_inventory[module]
            path = build / (module.replace(".", "/") + ".lean")
            need(original["source_sha256"] == expected[module]["source_sha256"] == digest(path)
                 and original["objects"] == objects(path.with_suffix(".olean")),
                 "Authenticated prefix source or native object inventory changed: " + module)
        running = set()

        def resolve_object(module):
            rel = Path(module.replace(".", "/") + ".olean")
            found = next((p / rel for p in paths if (p / rel).is_file()), None)
            need(found is not None, "Missing genuine imported object: " + module)
            return found

        def compile_module(module):
            if module in summary["records"]:
                return
            need(module not in running, "Cyclic local module imports")
            running.add(module)
            source = build / (module.replace(".", "/") + ".lean")
            need(digest(source) == expected[module]["source_sha256"], "Compiler input changed")
            imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.read_text(), re.M)
            for dep in imports:
                if dep in expected:
                    compile_module(dep)
            direct = {dep: {"olean_sha256": digest(resolve_object(dep)), "sidecars": objects(resolve_object(dep))} for dep in imports}
            record = {"module": module, "source_sha256": expected[module]["source_sha256"], "runtime": runtime,
                      "direct_imports": direct, "canonical_ancestor": module in canonical, "stages": [], "complete": False}
            receipt = raw / (module + ".json")
            obj = source.with_suffix(".olean")
            commands = [("compiler", [lean, "--root=.", "-j1", "-M24000", "-DElab.async=false",
                                      *([] if module in canonical else ["-DwarningAsError=true"]),
                                      "-o", str(obj.relative_to(build)), str(source.relative_to(build))])]
            if module not in canonical:
                commands.append(("kernel", [str(checker), "-v", module]))
            if module in partial_required and receipt.is_file() and obj.is_file():
                need(digest(receipt) == prefix_inventory[module]["receipt_sha256"],
                     "Authenticated original receipt changed immediately before reuse: " + module)
                old = json.loads(receipt.read_bytes())
                # This is the sole old-cap exception. The module and receipt bytes
                # have already been bound to the exact fourteen-entry v2 certificate.
                reuse_commands = [(label, ["-M12000" if arg == "-M24000" else arg for arg in command])
                                  for label, command in commands]
                valid_logs = len(old.get("stages", [])) == len(reuse_commands)
                for previous, (label, command) in zip(old.get("stages", []), reuse_commands):
                    log = raw / (module + "." + label + ".log")
                    previous_argv = previous.get("argv", [])
                    portable_command = (len(previous_argv) == len(command) and Path(previous_argv[0]).name == Path(command[0]).name
                                        and previous_argv[1:] == command[1:])
                    valid_logs = (valid_logs and previous.get("stage") == label and portable_command
                                  and previous.get("exit_code") == 0 and log.is_file()
                                  and previous.get("combined_output") == log.name
                                  and previous.get("combined_output_sha256") == digest(log))
                    if valid_logs and module not in canonical:
                        prior_text = log.read_text(errors="replace")
                        valid_logs = "sorryAx" not in prior_text and (label != "kernel" or prior_text.strip() == "replaying " + module)
                if valid_logs and old.get("complete") and all(old.get(k) == record[k] for k in ("module", "source_sha256", "runtime", "direct_imports", "canonical_ancestor")) and old.get("objects") == objects(obj):
                    summary["records"][module] = old
                    summary["reused_modules"].append(module)
                    write_json(work / "summary.json", summary)
                    running.remove(module)
                    return
            need(module not in partial_required, "Authenticated partial object does not match current runtime/imports/logs: " + module)
            for label, command in commands:
                log = raw / (module + "." + label + ".log")
                resources = raw / (module + "." + label + ".resources")
                executed = ["/usr/bin/time", "-v", "-o", str(resources),
                            "timeout", "--kill-after=30s", "1800s", *command]
                start, stamp = time.monotonic(), datetime.now(timezone.utc).isoformat()
                with log.open("wb") as output:
                    proc = subprocess.run(executed, cwd=build, env=env, stdout=output, stderr=subprocess.STDOUT)
                text = log.read_text(errors="replace")
                record["stages"].append({"stage": label, "argv": command, "executed_argv": executed,
                                         "cwd": str(build), "utc": stamp, "seconds": round(time.monotonic()-start, 3),
                                         "exit_code": proc.returncode, "combined_output_sha256": digest(log), "combined_output": log.name,
                                         "resources_sha256": digest(resources), "resources": resources.name})
                write_json(receipt, record)
                print(module, label, proc.returncode, record["stages"][-1]["seconds"], flush=True)
                need(proc.returncode == 0, module + " " + label + " failed: " + text[-2000:])
                if module not in canonical:
                    need("sorryAx" not in text, "New theorem depends on sorryAx")
                if label == "kernel":
                    need(text.strip() == "replaying " + module, "Unexpected independent kernel output")
            need(obj.is_file(), "Missing native object")
            with obj.open("rb") as object_stream:
                need(object_stream.read(5) == b"olean", "Invalid native object")
            record.update(objects=objects(obj), complete=True)
            write_json(receipt, record)
            summary["records"][module] = record
            write_json(work / "summary.json", summary)
            running.remove(module)

        # Exactly one full-seed pass produces one final audit snapshot.
        for i in indices:
            compile_module(groups[i]["result"])
        assembly = f"Owner36AdaptiveSeed{seed}"
        if summary["all_groups"]:
            compile_module(assembly)
        audit = f"AdaptiveResultAudit{seed}"
        lines, claims = [], []
        for i in indices:
            group = groups[i]
            lines.append("import " + group["result"])
            data = group["data"].removesuffix("Data") + ".Owner36FullChecks"
            result = f"A325480Modular.AnchorCertificate.adaptive_{seed}_span_{group['lo']}_{group['hi']}"
            claims.extend([(data + ".allAuthentic", "Owner36Mask.Authentic " + data + ".packedOracle"),
                           (result, f"A325480Modular.AnchorCertificate.Covered {seed} {group['lo']} {group['hi']}")])
        if summary["all_groups"]:
            lines += ["import " + assembly]
            claims.append((f"A325480Modular.AnchorCertificate.checkedAdaptiveSeed{seed}", f"A325480Modular.checkOwnerSeed 36 {seed} = true"))
        lines += ["", "/-! Exact registered types and recursive axiom reports for the selected original adaptive results. -/", "",
                  "open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2", ""]
        for claim, typ in claims:
            lines += [f"example : {typ} := {claim}", "#check " + claim, "#print axioms " + claim]
        audit_source = ("\n".join(lines) + "\n").encode()
        stage(audit, audit_source, hashlib.sha256(audit_source).hexdigest(), {"generated_type_audit": True})
        compile_module(audit)
        audit_text = (raw / (audit + ".compiler.log")).read_text()
        reports = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit_text)
        need([n for n, _ in reports] == [c for c, _ in claims], "Axiom audit does not cover exact requested claims")
        axioms = {n: [a.strip() for a in value.split(",") if a.strip()] for n, value in reports}
        need(all(set(a) <= ALLOWED for a in axioms.values()), "Unapproved axiom in final result")
        need(len(summary["records"]) == 61 and set(summary["records"]) == set(expected)
             and set(summary["reused_modules"]) == partial_required and len(summary["reused_modules"]) == 14
             and len(claims) == 47 and len(indices) == 23 and summary["offsets"] == 71,
             "Full-seed success inventory differs from the exact sixty-one modules and forty-seven claims")
        write_json(work / "sources.json", expected)
        summary.update(complete=True, claims=[{"declaration": c, "expected_type": t, "axioms": axioms[c]} for c, t in claims],
                       assembly_checked=summary["all_groups"], source_identity="original immutable seed inputs with the explicitly pinned owned Lookup notation repair")
    except Exception as exc:
        summary["failure"] = str(exc)
        raise
    finally:
        write_json(work / "summary.json", summary)
        paths = [p for p in work.rglob("*") if p.is_file() and p.name != "SHA256SUMS"]
        (work / "SHA256SUMS").write_text("\n".join(digest(p) + "  " + p.relative_to(work).as_posix() for p in sorted(paths)) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
