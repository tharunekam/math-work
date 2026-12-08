#!/usr/bin/env python3
"""Compile, export, and ordinarily re-import disjoint numerical proof shards.

The production join alone exposes all_cores. The 64..66 canary uses the
identical transfer protocol but can expose only a theorem with both bounds.
External bundle SHA-256 arguments must come from the producing jobs, not
from the bundle being verified. This tool does not certify the graph stage.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tarfile


WORKER = "research/math-fleet/workers/w868"
COVER = "research/lefttosolve/Erdos595.erdos_595/w868/cover-nine"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TOTAL = 14664
PRESETS = {"canary": (64, 65, 66), "production": (0, 6875, TOTAL),
           "production-four": (0, 3137, 6875, 10776, TOTAL)}
ALL_SIDES = ("left", "right", "q0", "q1", "q2", "q3")


def is_production(preset: str) -> bool:
    return preset in ("production", "production-four")


def side_labels(preset: str) -> tuple[str, ...]:
    return ("q0", "q1", "q2", "q3") if preset == "production-four" else ("left", "right")


def side_bounds(preset: str, side: str) -> tuple[int, int]:
    labels = side_labels(preset)
    if side not in labels:
        raise ValueError(f"Unexpected side {side!r} for {preset!r}")
    i = labels.index(side)
    return PRESETS[preset][i:i+2]

CERTIFICATE = "8cfeeee9ece3ead3c4d57131fb30313cbef23c13c1f624de5ca9f1b7dc589abf"
TABLE = "a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9"
TABLE_MODULE = "7293cfe2d5eee26f7fa1d958097de5460f2c336dc2b02d4b30686699aae9192c"
PLAN = "988db07e54f772ef27517e108f1f06b1b3c177c2092f4fff8b8a643d11b59206"
PLANNER = "a16acfa3e25fe1cb9e42a5c16546d51448d6e542cb10650e0a2802f62270de85"
CAMPAIGN = "3ac29ac086d80a25740c1825a35ac8c9e89242389bb2a16b4995b1e5ccabc614"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha(path: Path) -> str:
    checksum = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            checksum.update(chunk)
    return checksum.hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def write_json(path: Path, value: object) -> None:
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    temp.replace(path)


def json_at(path: Path) -> dict:
    return json.loads(path.read_bytes())


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


def fresh(path: Path) -> Path:
    path = path.resolve()
    path.mkdir(parents=True, exist_ok=True)
    require(not any(path.iterdir()), "Output directory must be fresh: " + str(path))
    return path


def module_rel(name: str) -> PurePosixPath:
    require(re.fullmatch(r"W868Draft(?:\.[A-Za-z_][A-Za-z0-9_]*)+", name) is not None,
            "Invalid ordinary module name: " + name)
    return PurePosixPath(*name.split("."))


def git_head(repo: Path) -> str:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    require(re.fullmatch("[0-9a-f]{40}", head) is not None, "Invalid evidence commit")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ.get("GITHUB_SHA") == head, "Hosted checkout differs from triggering SHA")
    return head


def committed(repo: Path, relative: str, expected: str | None = None) -> Path:
    path = repo / relative
    data = path.read_bytes()
    require(subprocess.check_output(["git", "show", "HEAD:" + relative], cwd=repo) == data,
            "File differs from the immutable evidence commit: " + relative)
    require(expected is None or sha(data) == expected, "Frozen driver changed: " + relative)
    return path


def load_python(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, "Cannot load " + str(path))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def context(args):
    repo, out = args.evidence.resolve(), fresh(args.out_dir)
    head = git_head(repo)
    checker_path = committed(repo, WORKER + "/ci/hosted_modules.py")
    campaign_path = committed(repo, WORKER + "/experiments/nine_word_campaign.py", CAMPAIGN)
    planner_path = committed(repo, WORKER + "/experiments/nine_word_plan.py", PLANNER)
    own = committed(repo, WORKER + "/experiments/nine_word_shards.py")
    require(own.read_bytes() == Path(__file__).read_bytes(), "Invoked shard runner differs from commit")
    checker = load_python(checker_path, "w868_checker")
    require(checker.TOOLCHAIN == TOOLCHAIN and checker.COMPILER_COMMIT == COMPILER
            and checker.ALLOWED_AXIOMS == ALLOW, "Pinned checker policy mismatch")
    require({"-DautoImplicit=false", "-DwarningAsError=true", "-Dexponentiation.threshold=1024"}
            <= set(checker.LEAN_FLAGS), "Required exact elaborator options absent")
    tools = {"shards": file_sha(own), "hosted_checker": file_sha(checker_path),
             "campaign": file_sha(campaign_path), "planner": file_sha(planner_path)}
    return repo, out, head, checker, checker_path, campaign_path, planner_path, tools


def run(args: list[str], cwd: Path, log: Path, checker, env=None) -> dict:
    result = checker.run_command(args, cwd, os.environ.copy() if env is None else env, log)
    write_json(log.with_suffix(".command.json"), result)
    require(result["exit_code"] == 0, "Command failed; see " + str(log))
    return result


def contract(lo: int, hi: int) -> str:
    return (f"(k : Fin {TOTAL}) (lower : {lo} ≤ k.val) (upper : k.val < {hi}) :\n"
            "    W868.NineMasks.Result (W868.NineCatalogue.table9 k)\n"
            "      (28-W868.NineMasks.edgeCount (W868.NineCatalogue.table9 k))")


def branch_source(namespace: str, name: str, lo: int, hi: int, left: dict, right=None) -> str:
    imports = "public import " + left["module"] + "\n"
    if right is not None:
        require(left["stop"] == right["start"] and (lo, hi) == (left["start"], right["stop"]),
                "Nonadjacent children")
        imports += "public import " + right["module"] + "\n"
        body = (f"by\n  by_cases side : k.val < {right['start']}\n"
                f"  · exact {left['theorem']} k lower side\n"
                f"  · exact {right['theorem']} k (by omega) upper")
    else:
        require((left["start"], left["stop"]) == (lo, hi), "Alias interval differs")
        body = left["theorem"] + " k lower upper"
    return ("module\nprelude\n" + imports + "\n@[expose] public section\n"
            f"namespace {namespace}\n\ntheorem {name} {contract(lo, hi)} := {body}\n\n"
            f"end {namespace}\n\n#print axioms {namespace}.{name}\n")


def add_ranges(manifest: dict, base: Path, start: int, stop: int, head: str) -> tuple[dict, dict]:
    leaves = []
    for name in manifest["target_modules"]:
        match = re.fullmatch(r"W868Draft\.NineWordBatch(\d+)To(\d+)", name)
        require(match is not None, "Each numerical input must be an indexed batch")
        lo, hi = map(int, match.groups())
        theorem = f"W868.NineMasks.WordBatches.checked_{lo}_{hi}"
        row, = (m for m in manifest["modules"] if m["module"] == name)
        require(theorem in row["expected_declarations"] and 0 < hi-lo <= 32,
                "Batch does not provide its exact index theorem")
        leaves.append(dict(start=lo, stop=hi, module=name, theorem=theorem))
    leaves.sort(key=lambda r: r["start"])
    boundary = start
    for row in leaves:
        require(row["start"] == boundary, "Gap or overlap in shard")
        boundary = row["stop"]
    require(boundary == stop, "Incomplete shard")
    rows = list(manifest["modules"])
    def write(row: dict, source: str) -> None:
        require(not any(m["module"] == row["module"] for m in rows), "Duplicate proof module")
        path = base / "sources" / module_rel(row["module"]).with_suffix(".lean")
        with path.open("xb") as f:
            f.write(source.encode("utf-8"))
        rows.append(dict(module=row["module"], source_path=str(path.relative_to(base)),
                         sha256=file_sha(path), source_commit=head,
                         expected_declarations=[row["theorem"]]))
    ns = "W868.NineMasks.ShardRanges"
    def merge(children: list[dict]) -> dict:
        if len(children) == 1:
            return children[0]
        cut = len(children) // 2
        left, right = merge(children[:cut]), merge(children[cut:])
        lo, hi = left["start"], right["stop"]
        name = f"checked_{lo}_{hi}"
        result = dict(start=lo, stop=hi, module=f"W868Draft.NineShardRange{lo}To{hi}",
                      theorem=ns + "." + name)
        write(result, branch_source(ns, name, lo, hi, left, right))
        return result
    child = merge(leaves)
    ns = "W868.NineMasks.Shards"
    name = f"checked_{start}_{stop}"
    root = dict(start=start, stop=stop, module=f"W868Draft.NineShard{start}To{stop}",
                theorem=ns + "." + name, type=contract(start, stop))
    write(root, branch_source(ns, name, start, stop, child))
    return {**manifest, "modules": rows, "target_modules": [root["module"]]}, root


def validate_receipt(checker, v: dict, name: str, row: dict, head: str, raw: bytes) -> None:
    require(v["module"] == name and v["git_head"] == head and v["passed"] is True
            and v["status"] == "PASSED" and v["exit_code"] == 0 and v["source_identical"] is True
            and not v["failures"], "Missing passing strict receipt: " + name)
    require(v["compiler"]["toolchain"] == TOOLCHAIN and v["compiler"]["commit"] == COMPILER
            and set(v["allowed_axioms"]) == ALLOW, "Source compiler/policy mismatch: " + name)
    relative = str(module_rel(name).with_suffix(".lean"))
    obj = str(PurePosixPath(".lake/build/lib/lean") / module_rel(name).with_suffix(".olean"))
    exact_command = ["lake", "env", "lean", *checker.LEAN_FLAGS, "-o", obj, relative]
    require(v["command"] == exact_command and v["source"]["sha256"] == row["sha256"]
            and v["expected_declarations"] == row["expected_declarations"],
            "Per-module command/source/target mismatch: " + name)
    require(sha(raw) == v["stdout_sha256"], "Per-file stdout digest mismatch: " + name)
    axioms, failures = checker.audit_stdout(raw.decode("utf-8"), row["expected_declarations"])
    require(not failures and v["axioms"] == axioms, "Strict axiom audit failed: " + name)


def export_bundle(args, checker, out: Path, base: Path, head: str, tool_hashes: dict,
                  manifest: dict, manifest_path: Path, root: dict, plan_sha: str | None) -> dict:
    receipt_dir = out / "receipts"
    obj_root = out / "kernel-project/.lake/build/lib/lean"
    summary = json_at(receipt_dir / "summary.json")
    run_info = json_at(receipt_dir / "run.json")
    require(summary["passed"] is True and summary["passed_modules"] == len(manifest["modules"])
            and summary["expected_modules"] == len(manifest["modules"])
            and run_info["manifest_sha256"] == file_sha(manifest_path)
            and run_info["driver_sha256"] == tool_hashes["hosted_checker"]
            and run_info["git_head"] == head and not run_info["mathlib_used"],
            "Incomplete shard or different checker")
    files = {"evidence/input-manifest.json": manifest_path,
             "evidence/run.json": receipt_dir / "run.json",
             "evidence/summary.json": receipt_dir / "summary.json",
             "evidence/campaign.json": base / "campaign.json"}
    modules = []
    for row in manifest["modules"]:
        name, rel = row["module"], module_rel(row["module"])
        stem = name.replace(".", "-")
        rp = receipt_dir / (stem + ".json")
        sp = receipt_dir / (stem + ".stdout")
        v = json_at(rp)
        validate_receipt(checker, v, name, row, head, sp.read_bytes())
        source = (base / row["source_path"]).resolve()
        require(source.is_relative_to(base) and file_sha(source) == row["sha256"], "Source changed")
        source_key = "sources/" + str(rel.with_suffix(".lean"))
        receipt_key, stdout_key = "receipts/" + stem + ".json", "receipts/" + stem + ".stdout"
        files.update({source_key: source, receipt_key: rp, stdout_key: sp})
        artifacts = {}
        for suffix in (SUFFIXES if args.object_mode == "all" else (".olean",)):
            key = "objects/" + str(rel.with_suffix(suffix))
            path = obj_root / rel.with_suffix(suffix)
            if not path.is_file():
                require(suffix != ".olean", "Missing required public object: " + name)
                continue
            matching = [a for a in v["compiled_artifacts"] if Path(a["path"]).name == path.name]
            require(len(matching) == 1 and matching[0]["sha256"] == file_sha(path)
                    and matching[0]["bytes"] == path.stat().st_size, "Compiler object changed: " + key)
            artifacts[suffix] = key
            files[key] = path
        modules.append(dict(module=name, sha256=row["sha256"], source=source_key,
                            expected_declarations=row["expected_declarations"],
                            receipt=receipt_key, stdout=stdout_key, objects=artifacts))
    bindings = {k: os.environ.get(k) for k in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID",
                                                "GITHUB_RUN_ATTEMPT", "GITHUB_JOB", "RUNNER_OS", "RUNNER_ARCH")}
    metadata = {"schema_version": 1, "status": "STRICT_SHARD_VERIFIED", "preset": args.preset,
                "side": args.side, "root": root, "toolchain": TOOLCHAIN, "compiler_commit": COMPILER,
                "evidence_commit": head, "tool_hashes": tool_hashes, "hosted_context": bindings,
                "platform": run_info["platform"],
                "certificate_sha256": CERTIFICATE, "sorted_cores_sha256": TABLE,
                "table_module_sha256": TABLE_MODULE, "interval_plan_sha256": plan_sha,
                "allowed_axioms": sorted(ALLOW), "lean_flags": list(checker.LEAN_FLAGS),
                "object_mode": args.object_mode, "modules": modules,
                "files": {k: {"sha256": file_sha(v), "bytes": v.stat().st_size}
                          for k, v in sorted(files.items())}}
    bundle_path = out / ("shard-" + args.side + ".tar.gz")
    meta = (json.dumps(metadata, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    with tarfile.open(bundle_path, "w:gz", compresslevel=3) as tar:
        info = tarfile.TarInfo("bundle.json")
        info.size = len(meta)
        tar.addfile(info, io.BytesIO(meta))
        for k, p in sorted(files.items()):
            info = tarfile.TarInfo(k)
            info.size = p.stat().st_size
            with p.open("rb") as src:
                tar.addfile(info, src)
    bundle_sha = file_sha(bundle_path)
    result = {"status": "STRICT_SHARD_VERIFIED", "root": root, "bundle_path": str(bundle_path),
              "bundle_sha256": bundle_sha, "bundle_metadata_sha256": sha(meta),
              "compiled_modules": len(modules), "graph_result_verified": False}
    write_json(out / "shard-result.json", result)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
            f.write("bundle_sha256=" + bundle_sha + "\n")
    return result


def build_shard(args) -> dict:
    repo, out, head, checker, checker_path, campaign_path, planner_path, tools = context(args)
    start, stop = side_bounds(args.preset, args.side)
    logs = out / "logs"
    logs.mkdir()
    plan_sha = None
    extra = []
    if is_production(args.preset):
        campaign = load_python(campaign_path, "w868_campaign")
        inp = out / "plan-inputs"
        inp.mkdir()
        for name, descriptor in campaign.ARCHIVES.items():
            campaign.extract_input(repo, name, descriptor, inp)
        p = out / "interval-plan.json"
        run([sys.executable, str(planner_path), str(inp / "nine-positive-certificates.jsonl.gz"),
             str(inp / "cores-9.json"), str(p)], out, logs / "plan.stdout", checker)
        plan_sha = file_sha(p)
        require(plan_sha == PLAN, "Production interval schedule differs from its fixed digest")
        extra = ["--interval-plan", str(p)]
    base = out / "campaign"
    run([sys.executable, str(campaign_path), "--evidence", str(repo), "--out-dir", str(base),
         "--start", str(start), "--count", str(stop-start),
         "--batch-size", "32" if is_production(args.preset) else "1",
         "--generate-only", *extra], out, logs / "generate.stdout", checker)
    numeric = json_at(base / "numeric-manifest.json")
    generation = json_at(base / "campaign.json")
    require(generation["evidence_commit"] == head and generation["source_generation_complete"] is True
            and generation["status"] == "GENERATED_PENDING_KERNEL"
            and generation["graph_result_verified"] is False, "Unbound generated campaign")
    require(generation["table_module_sha256"] == TABLE_MODULE
            and {i["sha256"] for i in generation["inputs"]} == {CERTIFICATE, TABLE}, "Input drift")
    if plan_sha is not None:
        require(generation["interval_plan"]["sha256"] == plan_sha, "Different schedule used by generator")
    # Second production wave: use the exact successful Q0/Q1 synthesis repair.
    # Preserve original generation metadata and authenticate the changed source bytes
    # in the actual compilation manifest. No mathematical proof terms are altered.
    if args.preset == "production-four" and args.side in ("q2", "q3"):
        repaired = []
        targets = set(numeric["target_modules"])
        for row in numeric["modules"]:
            if row["module"] not in targets:
                continue
            require(re.fullmatch(r"W868Draft\.NineWordBatch\d+To\d+", row["module"]) is not None,
                    "Unexpected second-wave numerical leaf")
            path = base / row["source_path"]
            raw = path.read_bytes()
            anchor = b"set_option maxRecDepth 8192\n"
            require(file_sha(path) == row["sha256"] and raw.count(anchor) == 1
                    and b"set_option synthInstance." not in raw, "Unexpected generated leaf")
            new = raw.replace(anchor, anchor + b"set_option synthInstance.maxSize 2048\nset_option synthInstance.maxHeartbeats 200000\n")
            path.write_bytes(new)
            repaired.append({"module": row["module"], "original_sha256": row["sha256"],
                             "repaired_sha256": file_sha(path)})
            row["sha256"] = file_sha(path)
        require(len(repaired) == len(targets) == (138 if args.side == "q2" else 135),
                "Second-wave leaf inventory differs")
        write_json(base / "second-wave-option-repairs.json", repaired)
    manifest, root = add_ranges(numeric, base, start, stop, head)
    mp = base / "shard-manifest.json"
    write_json(mp, manifest)
    checker.load_sources(manifest, mp, repo)
    pending = {"status": "GENERATED_PENDING_KERNEL", "preset": args.preset, "side": args.side,
               "start": start, "stop": stop, "root": root,
               "manifest_sha256": file_sha(mp), "graph_result_verified": False}
    write_json(out / "shard-result.json", pending)
    if args.generate_only:
        return pending
    run([sys.executable, str(checker_path), "--evidence", str(repo),
         "--workdir", str(out / "kernel-project"), "--receipts", str(out / "receipts"),
         "--manifest", str(mp), "--jobs", str(args.jobs)], out, logs / "kernel.stdout", checker)
    return export_bundle(args, checker, out, base, head, tools, manifest, mp, root, plan_sha)


def expect_root(preset: str, side: str) -> dict:
    lo, hi = side_bounds(preset, side)
    return {"start": lo, "stop": hi, "module": f"W868Draft.NineShard{lo}To{hi}",
            "theorem": f"W868.NineMasks.Shards.checked_{lo}_{hi}", "type": contract(lo, hi)}


def unpack(path: Path, expected_sha: str, destination: Path) -> tuple[dict, dict[str, Path]]:
    require(re.fullmatch(r"[0-9a-f]{64}", expected_sha) is not None
            and file_sha(path) == expected_sha, "Bundle differs from independently supplied digest")
    files = {}
    destination.mkdir()
    with tarfile.open(path, "r:gz") as tar:
        iterator = iter(tar)
        first = next(iterator, None)
        require(first is not None and first.name == "bundle.json" and first.isfile(),
                "First archive entry must be regular bundle.json")
        stream = tar.extractfile(first)
        require(stream is not None, "Missing inner manifest")
        metadata = json.load(stream)
        wanted = metadata["files"]
        for member in iterator:
            relative = PurePosixPath(member.name)
            require(member.isfile() and member.name == relative.as_posix() and not relative.is_absolute()
                    and ".." not in relative.parts and bool(relative.parts)
                    and member.name in wanted and member.name not in files, "Unexpected archive path")
            want = wanted[member.name]
            require(member.size == want["bytes"], "Inner file length changed: " + member.name)
            target = destination / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            src = tar.extractfile(member)
            require(src is not None, "Missing regular file body")
            checksum = hashlib.sha256()
            with target.open("xb") as dst:
                while chunk := src.read(1024 * 1024):
                    checksum.update(chunk)
                    dst.write(chunk)
            require(checksum.hexdigest() == want["sha256"], "Inner file digest differs: " + member.name)
            files[member.name] = target
    require(set(files) == set(wanted), "Missing authenticated archive member")
    return metadata, files


def check_import_bundle(meta: dict, files: dict, checker, head: str, tool_hashes: dict,
                        preset: str, side: str, producer_attempt: str | None = None) -> dict:
    root = expect_root(preset, side)
    expected_plan = PLAN if is_production(preset) else None
    require(meta["schema_version"] == 1 and meta["status"] == "STRICT_SHARD_VERIFIED"
            and meta["root"] == root and meta["preset"] == preset and meta["side"] == side,
            "Wrong shard domain/root contract")
    require(meta["toolchain"] == TOOLCHAIN and meta["compiler_commit"] == COMPILER
            and meta["evidence_commit"] == head and meta["tool_hashes"] == tool_hashes
            and set(meta["allowed_axioms"]) == ALLOW and meta["lean_flags"] == list(checker.LEAN_FLAGS),
            "Two-shard compiler, source provenance or proof policy differs")
    require((meta["certificate_sha256"], meta["sorted_cores_sha256"], meta["table_module_sha256"],
             meta["interval_plan_sha256"]) == (CERTIFICATE, TABLE, TABLE_MODULE, expected_plan),
            "Frozen proof corpus differs")
    origin = meta["hosted_context"]
    if os.environ.get("GITHUB_ACTIONS") == "true":
        for key in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID"):
            require(origin.get(key) == os.environ.get(key), "Bundle not from the same hosted run: " + key)
        current = os.environ.get("GITHUB_RUN_ATTEMPT", "")
        expected_attempt = current
        if preset == "production-four" and producer_attempt is not None:
            require(current.isdecimal() and producer_attempt.isdecimal()
                    and 1 <= int(producer_attempt) <= int(current), "Invalid independent producer attempt")
            expected_attempt = producer_attempt
        require(origin.get("GITHUB_RUN_ATTEMPT") == expected_attempt,
                "Bundle differs from its independently supplied workflow attempt")
    manifest = json_at(files["evidence/input-manifest.json"])
    run_info = json_at(files["evidence/run.json"])
    summary = json_at(files["evidence/summary.json"])
    require(run_info["git_head"] == head and run_info["compiler"]["commit"] == COMPILER
            and run_info["driver_sha256"] == tool_hashes["hosted_checker"]
            and run_info["manifest_sha256"] == file_sha(files["evidence/input-manifest.json"])
            and not run_info["mathlib_used"], "Inner preflight receipt differs")
    rows = {row["module"]: row for row in manifest["modules"]}
    require(len(rows) == len(manifest["modules"]) == len(meta["modules"])
            and manifest["target_modules"] == [root["module"]]
            and {row["module"] for row in meta["modules"]} == set(rows)
            and summary["passed"] is True and summary["passed_modules"] == len(rows)
            and summary["expected_modules"] == len(rows), "Shard module inventory mismatch")
    require("W868Draft.NineCatalogueData" in rows
            and rows["W868Draft.NineCatalogueData"]["sha256"] == TABLE_MODULE,
            "Required exact packed table missing")
    for module in meta["modules"]:
        name = module["module"]
        rel = module_rel(name)
        row = rows[name]
        source = files[module["source"]].read_bytes()
        require(module["source"] == "sources/" + str(rel.with_suffix(".lean"))
                and sha(source) == row["sha256"] == module["sha256"], "Imported module source mismatch")
        metadata = checker.source_metadata(source)
        require(metadata["expected_declarations"] == row["expected_declarations"]
                == module["expected_declarations"], "Axiom audit target differs")
        for dependency in metadata["imports"]:
            require(dependency in rows or dependency.split(".")[0] in {"Init", "Std", "Lean"},
                    "Shard missing a custom ordinary import")
        receipt = json_at(files[module["receipt"]])
        validate_receipt(checker, receipt, name, row, head, files[module["stdout"]].read_bytes())
        objects = module["objects"]
        require(".olean" in objects and set(objects) <= set(SUFFIXES), "Invalid object set")
        for suffix, key in objects.items():
            require(key == "objects/" + str(rel.with_suffix(suffix)), "Object path/module mismatch")
            compiled = [c for c in receipt["compiled_artifacts"]
                        if Path(c["path"]).name == rel.with_suffix(suffix).name]
            require(len(compiled) == 1 and compiled[0]["sha256"] == meta["files"][key]["sha256"]
                    and compiled[0]["bytes"] == meta["files"][key]["bytes"],
                    "Object was not produced by the authenticated strict compilation")
    require(rows[root["module"]]["expected_declarations"] == [root["theorem"]], "Unprinted shard root")
    return root


def join_source(preset: str, left: dict, right: dict) -> tuple[str, str, str, str]:
    lo, cut, hi = PRESETS[preset]
    require((left["start"], left["stop"], right["start"], right["stop"]) == (lo, cut, cut, hi),
            "Shards do not meet exactly at the chosen cut")
    if preset == "production":
        name, theorem = "W868Draft.NinePositiveVerified", "W868.NineMasks.all_cores"
        src = ("module\nprelude\n" + f"public import {left['module']}\npublic import {right['module']}\n\n"
               "@[expose] public section\nnamespace W868.NineMasks\n\n"
               f"theorem all_cores (k : Fin {TOTAL}) : Result (W868.NineCatalogue.table9 k)\n"
               "    (28-edgeCount (W868.NineCatalogue.table9 k)) := by\n"
               f"  by_cases side : k.val < {cut}\n"
               f"  · exact {left['theorem']} k (Nat.zero_le _) side\n"
               f"  · exact {right['theorem']} k (by omega) k.isLt\n\n"
               f"end W868.NineMasks\n\n#print axioms {theorem}\n")
        assertion = (f"example (k : Fin {TOTAL}) : W868.NineMasks.Result (W868.NineCatalogue.table9 k)\n"
                     f"    (28-W868.NineMasks.edgeCount (W868.NineCatalogue.table9 k)) := {theorem} k")
    else:
        name, theorem = "W868Draft.NineNumericJoinCanary", f"W868.NineMasks.JoinCanary.checked_{lo}_{hi}"
        src = branch_source("W868.NineMasks.JoinCanary", f"checked_{lo}_{hi}", lo, hi, left, right)
        assertion = f"example {contract(lo, hi)} := {theorem} k lower upper"
    probe = f"import {name}\n\n{assertion}\n\n#print axioms {theorem}\n"
    return name, theorem, src, probe


def compile_one(checker, project: Path, objects: Path, receipt_dir: Path, env: dict,
                name: str, source: str, expected: list[str], compiler: dict, head: str) -> dict:
    relative = module_rel(name).with_suffix(".lean")
    target = project / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as f:
        f.write(source.encode("utf-8"))
    require(checker.source_metadata(target.read_bytes())["expected_declarations"] == expected,
            "Ordinary import audit inventory differs")
    out = objects / module_rel(name).with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    require(not out.exists(), "Output module already present among imported objects")
    stem = name.replace(".", "-")
    stdout_path = receipt_dir / (stem + ".stdout")
    command = ["lake", "env", "lean", *checker.LEAN_FLAGS,
               "-o", str(out.relative_to(project)), str(relative)]
    launched = checker.run_command(command, project, env, stdout_path)
    raw = stdout_path.read_bytes()
    audits, failures = checker.audit_stdout(raw.decode("utf-8"), expected)
    if launched["exit_code"] != 0:
        failures.append("Compiler returned " + str(launched["exit_code"]))
    if not out.is_file():
        failures.append("Compiler produced no public object")
    if target.read_bytes() != source.encode("utf-8"):
        failures.append("Audited source changed during compilation")
    result = {**launched, "module": name, "expected_declarations": expected, "axioms": audits,
              "allowed_axioms": sorted(ALLOW), "passed": not failures, "failures": failures,
              "compiler": compiler, "git_head": head, "source_sha256": sha(source.encode("utf-8")),
              "public_object_sha256": file_sha(out) if out.is_file() else None,
              "stdout_sha256": sha(raw), "stdout_text": raw.decode("utf-8")}
    write_json(receipt_dir / (stem + ".json"), result)
    require(not failures, "Final ordinary-import compilation failed: " + name)
    return result


def join(args) -> dict:
    repo, out, head, checker, _, _, _, tools = context(args)
    receipt_dir = out / "receipts"
    receipt_dir.mkdir()
    project = out / "kernel-project"
    objects = project / ".lake/build/lib/lean"
    objects.mkdir(parents=True)
    sources = {}
    registered = {}
    origin_sha = {}
    platforms = []
    modes = []
    roots = {}
    labels = side_labels(args.preset)
    for extra in set(ALL_SIDES) - set(labels):
        require(all(getattr(args, extra+suffix, None) is None for suffix in ("", "_sha256", "_attempt")),
                "Unexpected additional producer " + extra)
    for side in labels:
        require(getattr(args, side, None) is not None and getattr(args, side + "_sha256", None) is not None,
                "Missing independently identified producer: " + side)
        path = getattr(args, side).resolve()
        expected = getattr(args, side + "_sha256")
        meta, members = unpack(path, expected, out / ("input-" + side))
        roots[side] = check_import_bundle(meta, members, checker, head, tools, args.preset, side,
                                            getattr(args, side + "_attempt", None))
        origin_sha[side] = expected
        platforms.append(meta["platform"])
        modes.append(meta["object_mode"])
        for row in meta["modules"]:
            name = row["module"]
            require(sources.setdefault(name, row["sha256"]) == row["sha256"],
                    "Common ordinary module has different source bytes: " + name)
            for suffix, key in row["objects"].items():
                dest = objects / module_rel(name).with_suffix(suffix)
                signature = meta["files"][key]["sha256"]
                if (name, suffix) in registered:
                    require(registered[(name, suffix)] == signature,
                            "Shared compiler object differs between shards: " + name + suffix)
                else:
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    os.link(members[key], dest)
                    registered[(name, suffix)] = signature
    require(len(set(modes)) == 1 and modes[0] in {"public", "all"}, "Shard object modes differ")
    for field in ("system", "machine"):
        require(len({p[field] for p in platforms}) == 1, "Incompatible binary platforms")
    import platform
    require((platforms[0]["system"], platforms[0]["machine"]) == (platform.system(), platform.machine()),
            "Final reader platform differs from producing kernels")
    (project / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    (project / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage w868_verified_join\nlean_lib W868Draft\n", encoding="utf-8")
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = str(objects)
    env["ELAN_TOOLCHAIN"] = TOOLCHAIN
    command = ["lake", "env", "lean"]
    vpath, hpath = receipt_dir / "lean-version.stdout", receipt_dir / "lean-githash.stdout"
    run([*command, "--version"], project, vpath, checker, env)
    run([*command, "--githash"], project, hpath, checker, env)
    version = vpath.read_text(encoding="utf-8").strip()
    require(re.search(r"\bversion 4\.33\.1(?:,|\s|\))", version) is not None
            and hpath.read_text(encoding="utf-8").strip() == COMPILER,
            "Final reader is not the exact required Lean compiler")
    compiler = dict(toolchain=TOOLCHAIN, version=version, commit=COMPILER)
    intermediate = []
    if args.preset == "production-four":
        halves = []
        for lo_id, hi_id in (("q0", "q1"), ("q2", "q3")):
            left, right = roots[lo_id], roots[hi_id]
            lo, hi = left["start"], right["stop"]
            require(left["stop"] == right["start"], "Misaligned quarter roots")
            short = f"checked_{lo}_{hi}"
            ns = "W868.NineMasks.QuarterHalves"
            middle = dict(start=lo, stop=hi, module=f"W868Draft.NineQuarterHalf{lo}To{hi}",
                          theorem=ns + "." + short)
            require(middle["module"] not in sources, "Supplied producer already claims an intermediate join")
            piece = branch_source(ns, short, lo, hi, left, right)
            rc = compile_one(checker, project, objects, receipt_dir, env, middle["module"],
                             piece, [middle["theorem"]], compiler, head)
            intermediate.append(rc)
            halves.append(middle)
        # Reuse the exact two-half production proof and traditional import interface.
        name, theorem, source, probe = join_source("production", *halves)
    else:
        name, theorem, source, probe = join_source(args.preset, roots["left"], roots["right"])
    require(name not in sources, "Input contained the final theorem module already")
    first = compile_one(checker, project, objects, receipt_dir, env, name, source, [theorem], compiler, head)
    legacy = compile_one(checker, project, objects, receipt_dir, env, "W868Draft.NineJoinOrdinaryProbe",
                         probe, [theorem], compiler, head)
    for (mod, suffix), checksum in registered.items():
        require(file_sha(objects / module_rel(mod).with_suffix(suffix)) == checksum,
                "Imported compiler object changed during final replay")
    result = {"status": "ALL_NUMERIC_CORES_KERNEL_VERIFIED" if is_production(args.preset)
              else "BOUNDED_TRANSFER_CANARY_KERNEL_VERIFIED",
              "preset": args.preset, "interval": list(PRESETS[args.preset]),
              "evidence_commit": head, "compiler": compiler, "tool_hashes": tools,
              "bundle_digests_from_producers": origin_sha, "ordinary_module_count": len(sources),
              "imported_object_count": len(registered), "object_mode": modes[0], "source_sha256_by_module": sources,
              "object_sha256_by_path": {str(module_rel(n).with_suffix(s)): v
                                       for (n, s), v in sorted(registered.items())},
              "root_module": name, "root_theorem": theorem, "root_receipt": first,
              "legacy_ordinary_import_receipt": legacy, "intermediate_join_receipts": intermediate,
              "graph_result_verified": False,
              "finished_at": utc()}
    write_json(out / "join-result.json", result)
    if args.preset == "production-four":
        for rc in [*intermediate, first, legacy]:
            raw_receipt = json.dumps(rc, ensure_ascii=False, indent=2) + "\n"
            checker.emit_record("W868_IMPORTED_JOIN_RECEIPT",
                                {"sha256": sha(raw_receipt.encode()), "receipt_json": raw_receipt})
    return {k: v for k, v in result.items()
            if k not in {"root_receipt", "legacy_ordinary_import_receipt", "intermediate_join_receipts",
                         "source_sha256_by_module", "object_sha256_by_path"}}


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest="command", required=True)
    make = commands.add_parser("build", help="Build one authenticated, independently typed shard")
    finish = commands.add_parser("join", help="Validate evidence, assemble, and legacy-import both shards")
    for cmd in (make, finish):
        cmd.add_argument("--evidence", type=Path, required=True)
        cmd.add_argument("--out-dir", type=Path, required=True)
        cmd.add_argument("--preset", choices=sorted(PRESETS), required=True)
    make.add_argument("--side", choices=ALL_SIDES, required=True)
    make.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    make.add_argument("--generate-only", action="store_true")
    make.add_argument("--object-mode", choices=["public", "all"], default="public",
                      help="All retains every receipt-bound private/server/IR companion too")
    for side in ALL_SIDES:
        finish.add_argument("--" + side, type=Path, help="Bundle file, not a directory")
        finish.add_argument("--" + side + "-attempt", help="Independent producer job run-attempt output")
        finish.add_argument("--" + side + "-sha256",
                            help="Independent digest emitted by the producing job (e.g. needs.job.outputs)")
    args = p.parse_args()
    try:
        result = build_shard(args) if args.command == "build" else join(args)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.CalledProcessError) as error:
        print("Shard processing failed: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
