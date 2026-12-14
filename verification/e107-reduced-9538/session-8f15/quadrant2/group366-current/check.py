"""Check unchanged Group366 proofs against the current Root and official checker.

This compatibility gate preserves the historical Group366 PROVED scope and all
original authors. It performs the full standard six-stock/fourteen-native gate
under the separately owned second-quadrant integration scope. No proof source is
edited, and no historical old-Root binary is reused.

Six original stock stages use exact import-derived ancestors. A separate native
layer checks the three isolated originals, three namespace wrappers and exact
group composition with strict compilation and fresh independent kernel replay.
No research object cache is used.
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


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STRICT_FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
                "-DwarningAsError=true", "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false", "--json"]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def fingerprint(path):
    need(path.is_file() and not path.is_symlink(), "Missing or symlinked file: " + str(path))
    count = path.stat().st_size
    sha, blob = hashlib.sha256(), hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            sha.update(block)
            blob.update(block)
    return {"bytes": count, "git_blob": blob.hexdigest(), "sha256": sha.hexdigest()}


def relative(text):
    path = Path(text)
    need(not path.is_absolute() and ".." not in path.parts, "Unsafe relative path")
    return path


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def copy(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)


def source_pin(row):
    return {key: row[key] for key in ("bytes", "git_blob", "sha256")}


def sidecars(primary):
    need(primary.is_file(), "Missing native object: " + str(primary))
    with primary.open("rb") as stream:
        need(stream.read(5) == b"olean", "Invalid native object format")
    return {path.name: fingerprint(path)
            for path in sorted(primary.parent.glob(primary.stem + ".olean*"))
            if path.is_file()}


def imports_of(source):
    return re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", source.read_text(), re.M)


def candidate_ancestors(row, introduced, canonical_modules):
    """Return only actual already-introduced reduction ancestors, in dependency order."""
    by_module = {r["module"]: r for r in introduced}
    need(len(by_module) == len(introduced) <= 6, "Duplicate or excessive introduced modules")
    need(row["module"] in by_module, "Current stock source was not introduced")
    result, active, done = [], {row["module"]}, set()
    pending = [(name, False) for name in reversed(row["imports"])]
    while pending:
        module, leaving = pending.pop()
        if module in canonical_modules:
            continue
        need(module in by_module, "Unknown or not-yet-introduced source ancestor: " + module)
        ancestor = by_module[module]
        need(ancestor["expected"]["type"] == "reduction", "Stock ancestor is a sibling proof: " + module)
        if leaving:
            active.remove(module)
            done.add(module)
            result.append(ancestor)
        elif module not in done:
            need(module not in active, "Candidate import cycle: " + module)
            active.add(module)
            pending.append((module, True))
            pending.extend((name, False) for name in reversed(ancestor["imports"]))
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("request", type=Path)
    for name in ("upstream", "formal", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    request = json.loads(args.request.read_bytes())
    upstream, formal, output = (getattr(args, n).resolve() for n in ("upstream", "formal", "output"))
    output.mkdir(parents=True, exist_ok=True)
    began = time.monotonic()
    summary = {
        "schema": "e107-group366-stock-native-receipt-v1",
        "session": request["session"], "scope": request["scope"],
        "complete": False, "stock_sequence_accepted": False,
        "strict_native_sequence_accepted": False, "failure": None,
        "root_problem_proved": False, "all_990_canonical_leaves_proved": False,
        "publication_performed": False, "group366_closed": False,
        "github_sha": os.environ.get("GITHUB_SHA"),
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "driver_sha256": fingerprint(Path(__file__).resolve())["sha256"],
        "request_sha256": fingerprint(args.request.resolve())["sha256"],
        "execution_policy": request["execution"],
        "stock": {}, "native": {}, "commands": [],
    }

    def save():
        write_json(output / "summary.json", summary)

    def command(label, argv, cwd, env, seconds):
        need(time.monotonic() - began + seconds + 60 <= 18000,
             "Do not start a command that could overrun the 300-minute driver budget")
        directory = output / "raw"
        directory.mkdir(exist_ok=True)
        stdout, stderr, resources, receipt = (
            directory / (label + suffix)
            for suffix in (".stdout", ".stderr", ".resources", ".json"))
        executed = ["/usr/bin/time", "-v", "-o", str(resources),
                    "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
        record = {"label": label, "argv": argv, "executed_argv": executed,
                  "cwd": str(cwd), "utc": datetime.now(timezone.utc).isoformat(),
                  "timeout_seconds": seconds, "kill_grace_seconds": 30,
                  "stdout": stdout.relative_to(output).as_posix(),
                  "stderr": stderr.relative_to(output).as_posix(),
                  "resources": resources.relative_to(output).as_posix(),
                  "completed": False}
        summary["commands"].append(record)
        write_json(receipt, record)
        save()
        start = time.monotonic()
        with stdout.open("wb") as out, stderr.open("wb") as err:
            proc = subprocess.run(executed, cwd=cwd, env=env, stdout=out, stderr=err)
        record.update(exit_code=proc.returncode, seconds=round(time.monotonic() - start, 3),
                      completed=True, stdout_sha256=fingerprint(stdout)["sha256"],
                      stderr_sha256=fingerprint(stderr)["sha256"],
                      resources_sha256=fingerprint(resources)["sha256"])
        write_json(receipt, record)
        save()
        print(label, proc.returncode, record["seconds"], flush=True)
        return stdout, stderr, record

    all_inputs = request["upstream"]["trusted_files"] + request["canonical"]

    def snapshot():
        found = {}
        for row in all_inputs:
            source = upstream / relative(row["path"])
            actual = fingerprint(source)
            need(actual["git_blob"] == row["git_blob"] and actual["bytes"] == row["bytes"],
                 "Trusted upstream input differs: " + row["path"])
            if "sha256" in row:
                need(actual["sha256"] == row["sha256"], "Canonical SHA differs: " + row["path"])
            need(git(upstream, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                 "Trusted input is not in the pinned upstream tree")
            found[row["path"]] = actual
        return found

    def stock_objects(rows):
        found = {}
        library = formal / ".lake/build/lib/lean"
        for row in rows:
            module = row["module"]
            rel = Path(module.replace(".", "/"))
            source = formal / rel.with_suffix(".lean")
            primary = library / rel.with_suffix(".olean")
            need(fingerprint(source) == source_pin(row), "Stock-staged source differs: " + module)
            record = {"source": fingerprint(source), "objects": sidecars(primary)}
            targets = [source] + [primary.parent / name for name in record["objects"]]
            trace = library / rel.with_suffix(".trace")
            if trace.is_file():
                record["lake_trace"] = fingerprint(trace)
                targets.append(trace)
            for src in targets:
                dst = output / "stock-modules" / (
                    src.relative_to(formal) if src == source else src.relative_to(library))
                if dst.exists():
                    need(fingerprint(dst) == fingerprint(src), "Earlier stock module changed: " + module)
                else:
                    copy(src, dst)
            found[module] = record
        return found

    def parse_diagnostics(stdout, stderr, source, audit_names=None):
        need(stderr.read_bytes() == b"", "Unexpected native compiler stderr")
        messages, reports = [], []
        expected_positions = {}
        if audit_names is not None:
            for line, text in enumerate(source.read_text().splitlines(), 1):
                if text.startswith("#print axioms "):
                    expected_positions[text.removeprefix("#print axioms ")] = line
        for line in stdout.read_text().splitlines():
            if not line.strip():
                continue
            item = json.loads(line)
            messages.append(item)
            need(item.get("severity") == "information", "Non-information native diagnostic")
            text = str(item.get("data", ""))
            match = re.fullmatch(
                r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                text.strip())
            if match:
                name = match.group(1)
                axioms = [a.strip() for a in (match.group(2) or "").split(",") if a.strip()]
                need(set(axioms) <= ALLOWED, "Unapproved recursive axiom: " + name)
                need(audit_names is not None and name in expected_positions,
                     "Unexpected axiom report declaration")
                need(Path(item.get("fileName", "")).name == source.name
                     and item.get("pos", {}).get("line") == expected_positions[name]
                     and item.get("pos", {}).get("column") == 0,
                     "Axiom report is not at its exact generated source position")
                reports.append({"name": name, "axioms": axioms, "message": item})
        if audit_names is not None:
            need([r["name"] for r in reports] == audit_names, "Incomplete ordered public axiom audit")
        else:
            need(not reports, "Original source unexpectedly emits an axiom report")
        return messages, reports

    save()
    try:
        need(request["schema"] == "e107-group366-stock-native-v1" and request["enabled"] is True,
             "Request is not a reviewed enabled E107 gate")
        need(request["session"] == "sess-20261214-0409-8f15", "Wrong owning session")
        need(request["execution"] == {
            "stock_options_unchanged": True, "stock_stage_timeout_seconds": 60,
            "stock_build_timeout_seconds": 1200, "stock_submission_timeout_seconds": 1800,
            "stock_outer_timeout_seconds": 3600, "native_timeout_seconds": 1800,
            "outer_kill_grace_seconds": 30, "driver_budget_seconds": 18000,
            "strict_compiler_flags": STRICT_FLAGS}, "Unexpected execution policy")
        stages = request["stages"]
        validation_sources = request["validation_sources"]
        audits = request["audits"]
        need([r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf10", "leaf11", "leaf12"],
             "Wrong original stock inventory")
        need([r["expected"]["type"] for r in stages] == ["reduction", "reduction", "reduction", "step", "step", "step"],
             "Wrong original stock source kinds")
        need([r["hypothesis_count"] for r in stages] == [4, 4, 3, 0, 0, 0], "Wrong original hypothesis inventory")
        need([r["id"] for r in validation_sources] == ["wrapper10", "wrapper11", "wrapper12", "close_group"],
             "Wrong native-only validation inventory")
        need([r["module"] for r in validation_sources] == [
            "E107Group366ValidationLeaf10_82f0", "E107Group366ValidationLeaf11_82f0",
            "E107Group366ValidationLeaf12_82f0", "E107Group366CloseGroup82f0"], "Wrong validation module names")
        need([r["theorem"] for r in validation_sources] == [
            "E107Group366Leaf10_82f0.OMA.solution", "E107Group366Leaf11_82f0.OMA.solution",
            "E107Group366Leaf12_82f0.OMA.solution", "E107Group366_82f0.closed"], "Wrong validation theorem names")
        need(stages[1]["imports"] == [stages[0]["module"]]
             and stages[2]["imports"] == [stages[1]["module"]]
             and all(r["imports"] == [stages[2]["module"]] for r in stages[3:]),
             "Original sources are not the exact common-parent sibling graph")
        need(all(r["imports"] == [stages[2]["module"]] for r in validation_sources[:3])
             and validation_sources[3]["imports"] == [r["module"] for r in validation_sources[:3]],
             "Validation sources import an original leaf or the wrong wrapper graph")
        need([r["target"] for r in validation_sources[:3]] == [r["expected"]["target"] for r in stages[3:]]
             and validation_sources[3]["target"] == stages[2]["expected"]["target"],
             "Validation targets are not the original sibling and unconditional group types")
        need([r["id"] for r in audits] == ["leaf10", "leaf11", "leaf12", "combined"], "Wrong audit inventory")
        need([r["imports"] for r in audits] == [[r["module"]] for r in stages[3:]]
             + [[validation_sources[3]["module"]]], "Original and combined audits are not isolated")
        for index, audit in enumerate(audits):
            count = 8 if index < 3 else 4
            need(NAME.fullmatch(audit["module"]) and len(audit["axiom_names"]) == count
                 and len(set(audit["axiom_names"])) == count
                 and all(NAME.fullmatch(n) for n in audit["axiom_names"]), "Wrong ordered public audit inventory")
            need(len(audit["examples"]) == 4, "Wrong exact-type audit inventory")
        all_sources = stages + validation_sources
        stock_ids = {r["id"] for r in stages}
        all_source_modules = {r["module"] for r in all_sources}
        expected_native_modules = all_source_modules | {r["module"] for r in audits}
        canonical_modules = {r["module"] for r in request["canonical"]}
        need(len({r["id"] for r in all_sources}) == len(all_sources) == len(all_source_modules) == 10,
             "Duplicate source identity or wrong source count")
        need(len(expected_native_modules) == 14 and len(canonical_modules) == 6
             and canonical_modules.isdisjoint(expected_native_modules), "Native module identity overlap")
        need(request["proof_source_cap_bytes"] == 524288, "Changed source cap")
        need(request["native_seed_stock_stage"] == "leaf12", "Wrong canonical seed stock anchor")
        checkout = Path(git(args.request.resolve().parent, "rev-parse", "--show-toplevel")).resolve()
        head = git(checkout, "rev-parse", "HEAD")
        need(head == os.environ.get("GITHUB_SHA"), "Driver is not the actual hosted commit")
        summary["driver_checkout_commit"] = head
        for file in (Path(__file__).resolve(), args.request.resolve(),
                     checkout / relative(request["workflow_path"])):
            rel = file.relative_to(checkout).as_posix()
            need(subprocess.check_output(["git", "-C", str(checkout), "show", "HEAD:" + rel])
                 == file.read_bytes(), "Uncommitted executing harness input: " + rel)
            copy(file, output / "provenance" / file.name)
        summary["workflow_sha256"] = fingerprint(checkout / request["workflow_path"])["sha256"]
        for root, pin in ((upstream, request["upstream"]), (formal, request["runtime"])):
            need(git(root, "rev-parse", "HEAD") == pin["commit"], "Wrong immutable checkout")
            need(not git(root, "diff", "--name-only", "HEAD", "--"), "Tracked checkout modified before run")
        need(git(upstream, "rev-parse", "HEAD:tools") == request["upstream"]["tools_tree"],
             "Wrong complete upstream tools tree")
        summary["inputs_before"] = snapshot()
        for row in all_inputs:
            copy(upstream / row["path"], output / "inputs/upstream" / row["path"])
        sources = {}
        for row in all_sources:
            need(NAME.fullmatch(row["module"]), "Unsafe native module")
            source = checkout / relative(row["source_path"])
            need(fingerprint(source) == source_pin(row), "Candidate bytes differ: " + row["id"])
            need(row["bytes"] <= request["proof_source_cap_bytes"], "Source exceeds unchanged per-file cap")
            need(git(checkout, "rev-parse", "HEAD:" + row["source_path"]) == row["git_blob"],
                 "Candidate is not in actual driver checkout")
            need(imports_of(source) == row["imports"], "Candidate has unexpected imports")
            if row["id"] in stock_ids:
                target = upstream / relative(row["path"])
                exists = subprocess.run(
                    ["git", "-C", str(upstream), "cat-file", "-e", "HEAD:" + row["path"]],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
                need(not exists and not target.exists(), "Candidate destination already exists on pinned upstream")
                copy(source, output / "inputs/candidates" / row["path"])
            else:
                copy(source, output / "inputs/validation" / (row["module"].replace(".", "/") + ".lean"))
            sources[row["id"]] = source
        summary["candidate_sources"] = stages
        summary["validation_sources"] = validation_sources
        runtime_pin = request["runtime"]
        catalog = json.loads((upstream / "data/catalog.json").read_bytes())
        need(catalog["meta"]["upstreamCommit"] == runtime_pin["commit"], "Catalog/runtime pin differs")
        need((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
             "Wrong original toolchain")
        lock = formal / "lake-manifest.json"
        need(fingerprint(lock)["sha256"] == runtime_pin["lake_manifest_sha256"], "Wrong original lockfile")
        packages = json.loads(lock.read_bytes())["packages"]
        for package in packages:
            need(git(formal / ".lake/packages" / package["name"], "rev-parse", "HEAD") == package["rev"],
                 "Wrong pinned package: " + package["name"])
        need(next(p["rev"] for p in packages if p["name"] == "mathlib") == runtime_pin["mathlib_commit"],
             "Wrong Mathlib revision")
        lean, lake = shutil.which("lean"), shutil.which("lake")
        need(lean and lake, "Official Lean and Lake unavailable")
        prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
        checker = prefix / "bin/leanchecker"
        version = subprocess.check_output([lean, "--version"], text=True).strip()
        need("version 4.33.1," in version and runtime_pin["lean_commit"] in version, "Wrong compiler")
        runtime = {"version": version, "formal_commit": runtime_pin["commit"],
                   "mathlib_commit": runtime_pin["mathlib_commit"],
                   "compiler_sha256": fingerprint(Path(lean))["sha256"],
                   "lake_sha256": fingerprint(Path(lake))["sha256"],
                   "leanchecker_sha256": fingerprint(checker)["sha256"],
                   "lake_manifest_sha256": fingerprint(lock)["sha256"],
                   "packages": [{"name": p["name"], "rev": p["rev"]} for p in packages]}
        for key in ("compiler_sha256", "lake_sha256", "leanchecker_sha256", "lake_manifest_sha256"):
            need(runtime[key] == runtime_pin[key], "Official runtime digest differs: " + key)
        summary["runtime"] = runtime
        write_json(output / "runtime.json", runtime)
        for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            copy(formal / filename, output / "runtime-before" / filename)
        for library in ("OMAStatements", "OMAReductions"):
            need(not (formal / library).exists()
                 and not (formal / ".lake/build/lib/lean" / library).exists(),
                 "Canonical environment must start without copied OMA source/objects")
        for name in ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE",
                     "LEAN_PATH", "LEAN_SYSROOT"):
            need(not os.environ.get(name), "Unexpected inherited checker setting: " + name)
        stock_env = dict(os.environ, OMA_FC=str(formal))
        summary["stock_environment"] = {"OMA_FC": str(formal),
                                       "OMA_NO_LOCAL_CHECKS": os.environ.get("OMA_NO_LOCAL_CHECKS")}
        introduced = []
        for row in stages:
            stage = row["id"]
            copy(sources[stage], upstream / row["path"])
            introduced.append(row)
            verdict_path = output / "stock" / stage / "verdict.json"
            verdict_path.parent.mkdir(parents=True, exist_ok=True)
            argv = ["bash", "tools/check.sh", row["path"], str(verdict_path)]
            stdout, stderr, record = command("stock-" + stage, argv, upstream, stock_env, 3600)
            state = {"command": record, "accepted": False}
            summary["stock"][stage] = state
            if verdict_path.is_file():
                state["verdict_sha256"] = fingerprint(verdict_path)["sha256"]
                state["verdict"] = json.loads(verdict_path.read_bytes())
            save()
            need(record["exit_code"] == 0, "Unchanged stock check failed: " + stage)
            verdict = state.get("verdict", {})
            need(verdict.get("file") == row["path"] and verdict.get("ok") is True
                 and verdict.get("errors") == [], "Wrong stock source or lint verdict")
            for key, value in row["expected"].items():
                need(verdict.get(key) == value, "Stock verdict mismatch: " + stage + "/" + key)
            need(len(verdict.get("hypotheses", [])) == row["hypothesis_count"],
                 "Wrong stock hypothesis inventory")
            log = verdict.get("log", "")
            markers = re.findall(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log)
            need("OMA guard: ok" in log and len(markers) == 1, "Missing stock guard/nonce")
            pattern = (r"'" + re.escape(row["expected"]["theorem"]) +
                       r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
            reports = list(re.finditer(pattern, log))
            need(len(reports) == 1 and reports[0].start() > log.index(markers[0]),
                 "Wrong final stock theorem axiom report")
            used = [a.strip() for a in (reports[0].group(1) or "").split(",") if a.strip()]
            need(set(used) <= ALLOWED, "Unapproved stock theorem axiom")
            for prior in introduced:
                need(fingerprint(upstream / prior["path"]) == source_pin(prior)
                     and fingerprint(sources[prior["id"]]) == source_pin(prior),
                     "Candidate source changed during stock execution")
            need(snapshot() == summary["inputs_before"], "Trusted input changed during stock execution")
            ancestors = candidate_ancestors(row, introduced, canonical_modules)
            expected_modules = request["canonical"] + ancestors
            state["ancestor_modules"] = [r["module"] for r in expected_modules]
            state.update(accepted=True, axioms=used, modules=stock_objects(expected_modules))
            save()
        summary["stock_sequence_accepted"] = True
        save()

        # New strict native objects use a separate search-root prefix. The
        # unchanged stock-built ancestor objects remain untouched and retained.
        build = output / "native/build"
        need(not build.exists(), "Native output root must be fresh")
        build.mkdir(parents=True)

        # Lean resolves a module prefix at the first matching search root.
        # Seed only the six genuine canonical ancestors into this fresh prefix;
        # stock candidate objects are never reused for strict native compilation.
        canonical = request["canonical"]
        canonical_modules = {row["module"] for row in canonical}
        candidate_modules = expected_native_modules
        need(len(canonical) == len(canonical_modules) == 6
             and canonical_modules.isdisjoint(candidate_modules),
             "Canonical/candidate native module overlap or wrong ancestor inventory")
        seeded = {}
        for row in canonical:
            module = row["module"]
            need(NAME.fullmatch(module) and module.startswith("OMAReductions."),
                 "Unsafe canonical native module")
            rel = Path(module.replace(".", "/"))
            original_source = formal / rel.with_suffix(".lean")
            original_primary = formal / ".lake/build/lib/lean" / rel.with_suffix(".olean")
            native_primary = build / rel.with_suffix(".olean")
            stock_record = summary["stock"][request["native_seed_stock_stage"]]["modules"][module]
            need(fingerprint(original_source) == fingerprint(upstream / row["path"])
                 == stock_record["source"] == source_pin(row),
                 "Canonical seed source is not the genuine pinned ancestor")
            original_objects = sidecars(original_primary)
            need(original_objects == stock_record["objects"],
                 "Stock ancestor objects changed before native seeding")
            need(not list(native_primary.parent.glob(native_primary.stem + ".olean*")),
                 "Canonical native destination is not fresh")
            for name, identity in original_objects.items():
                original = original_primary.parent / name
                destination = native_primary.parent / name
                need(not destination.exists(), "Canonical seed destination already exists")
                copy(original, destination)
                need(fingerprint(destination) == identity == fingerprint(original),
                     "Canonical native object copy differs from untouched stock object")
            need(sidecars(native_primary) == original_objects,
                 "Canonical native sidecar inventory differs after copying")
            seeded[module] = {"source": stock_record["source"],
                              "stock_path": str(original_primary),
                              "native_path": str(native_primary),
                              "objects": original_objects}
        summary["native_canonical_inputs"] = seeded
        save()

        search = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"],
                                         cwd=formal, text=True).strip()
        paths = [build] + [(formal / p).resolve() for p in search.split(os.pathsep) if p]
        paths += [prefix / "lib/lean"]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                   LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
        summary["native_search_roots"] = list(map(str, paths))

        def resolve_object(module):
            rel = Path(module.replace(".", "/") + ".olean")
            for base in paths:
                if (base / rel).is_file():
                    return base / rel
            raise ValueError("Missing genuine imported object: " + module)

        def native(module, source, expected_imports, audit_names=None):
            need(imports_of(source) == expected_imports, "Native import list differs")
            direct = {name: {"path": str(resolve_object(name)),
                             "objects": sidecars(resolve_object(name))}
                      for name in expected_imports}
            record = {"source": fingerprint(source), "imports": direct, "complete": False}
            summary["native"][module] = record
            save()
            primary = source.with_suffix(".olean")
            need(not list(primary.parent.glob(primary.stem + ".olean*")), "Preexisting new native object")
            argv = [lean, *STRICT_FLAGS, "-o", str(primary.relative_to(build)),
                    str(source.relative_to(build))]
            out, err, compiler_record = command("native-" + module + "-compiler", argv, build, env, 1800)
            record["compiler"] = compiler_record
            save()
            need(compiler_record["exit_code"] == 0, "Strict native compiler failed: " + module)
            diagnostics, axiom_reports = parse_diagnostics(out, err, source, audit_names)
            record.update(diagnostics=diagnostics, axiom_reports=axiom_reports,
                          objects=sidecars(primary))
            save()
            out, err, kernel_record = command("native-" + module + "-kernel",
                                              [str(checker), "-v", module], build, env, 1800)
            record["kernel"] = kernel_record
            save()
            need(kernel_record["exit_code"] == 0, "Independent kernel failed: " + module)
            need(err.read_bytes() == b"" and out.read_text().strip() == "replaying " + module,
                 "Unexpected independent kernel output")
            need(record["objects"] == sidecars(primary), "Native object changed during kernel replay")
            need(direct == {name: {"path": str(resolve_object(name)),
                                   "objects": sidecars(resolve_object(name))}
                            for name in expected_imports}, "Native import changed during replay")
            record["complete"] = True
            save()

        for row in all_sources:
            source = build / (row["module"].replace(".", "/") + ".lean")
            copy(sources[row["id"]], source)
            need(fingerprint(source) == source_pin(row), "Strict source is not byte-identical")
            native(row["module"], source, row["imports"])
        summary["generated_audits"] = {}
        for audit in audits:
            lines = ["import " + name for name in audit["imports"]]
            lines.extend(["", "/-! Exact Group366 " + audit["id"] + " public type and axiom contracts. -/", ""])
            lines.extend("example : " + row["type"] + " := " + row["term"] for row in audit["examples"])
            lines.append("")
            for name in audit["axiom_names"]:
                lines.extend(["#check " + name, "#print axioms " + name])
            source = build / (audit["module"] + ".lean")
            source.write_text("\n".join(lines) + "\n")
            summary["generated_audits"][audit["id"]] = {"source": fingerprint(source), "contract": audit}
            save()
            native(audit["module"], source, audit["imports"], audit["axiom_names"])
        need(set(summary["native"]) == expected_native_modules and len(summary["native"]) == 14
             and all(r["complete"] for r in summary["native"].values()),
             "Incomplete strict compiler/kernel module inventory")
        need(set(summary["stock"]) == stock_ids and all(r["accepted"] for r in summary["stock"].values()),
             "Incomplete original stock inventory")
        need(len(summary["generated_audits"]) == 4
             and sum(len(a["examples"]) for a in audits) == 16
             and sum(len(summary["native"][a["module"]]["axiom_reports"]) for a in audits) == 28,
             "Incomplete public type or ordered axiom audit inventory")
        need(len(summary["commands"]) == 34, "Wrong complete raw command inventory")
        for row in canonical:
            module = row["module"]
            rel = Path(module.replace(".", "/"))
            original_source = formal / rel.with_suffix(".lean")
            record = seeded[module]
            need(fingerprint(original_source) == fingerprint(upstream / row["path"])
                 == record["source"] == source_pin(row),
                 "Canonical seed source changed during native verification")
            need(sidecars(Path(record["stock_path"])) == sidecars(Path(record["native_path"]))
                 == record["objects"],
                 "Canonical original or seeded object changed during native verification")
        summary["inputs_after"] = snapshot()
        need(summary["inputs_after"] == summary["inputs_before"], "Final trusted source mismatch")
        for row in stages:
            need(fingerprint(sources[row["id"]]) == fingerprint(upstream / row["path"]) == source_pin(row),
                 "Final candidate identity mismatch")
        for row in validation_sources:
            native_source = build / (row["module"].replace(".", "/") + ".lean")
            need(fingerprint(sources[row["id"]]) == fingerprint(native_source) == source_pin(row),
                 "Final validation-only source identity mismatch")
        for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            copy(formal / filename, output / "runtime-after" / filename)
        for filename in ("lake-manifest.json", "lean-toolchain"):
            need((output / "runtime-before" / filename).read_bytes() ==
                 (output / "runtime-after" / filename).read_bytes(), "Runtime lock/toolchain changed")
        need(fingerprint(Path(lean))["sha256"] == runtime["compiler_sha256"]
             and fingerprint(Path(lake))["sha256"] == runtime["lake_sha256"]
             and fingerprint(checker)["sha256"] == runtime["leanchecker_sha256"], "Runtime executable changed")
        for package in packages:
            need(git(formal / ".lake/packages" / package["name"], "rev-parse", "HEAD") == package["rev"],
                 "Runtime package changed")
        need(set(git(formal, "diff", "--name-only", "HEAD", "--").splitlines()) <= {"lakefile.toml"},
             "Original Formal Conjectures source changed")
        summary.update(complete=True, strict_native_sequence_accepted=True, group366_closed=True,
                       result="Exact Group366 original leaves accepted by unchanged stock checks; separate fresh namespace wrappers and unconditional quadrant.H2 composition accepted by strict compiler, kernel, exact-type and ordered-axiom gates. Only cases366 through375 close; other quadrant premises remain open.")
        print(json.dumps({"complete": True, "stock_stages": [r["id"] for r in stages],
                          "native_modules": 14, "public_type_examples": 16, "public_axiom_reports": 28,
                          "raw_commands": 34, "group366_closed": True,
                          "root_problem_proved": False}), flush=True)
    except Exception as error:
        summary["failure"] = str(error)
        print("Canonical verification did not complete: " + str(error), flush=True)
    finally:
        save()
        files = sorted(p for p in output.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
        (output / "SHA256SUMS").write_text(
            "".join(fingerprint(p)["sha256"] + "  " + p.relative_to(output).as_posix() + "\n"
                    for p in files))
    return 0 if summary["complete"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
