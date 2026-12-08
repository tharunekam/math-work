#!/usr/bin/env python3
"""Recover Q0 using authenticated original receipts and objects, not a full recompile.

The old and new provenance are deliberately separate. This is a quarter-level
kernel result only. It does not emit a same-run production bundle, and the
future four-quarter join must explicitly authenticate both producer histories.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import zipfile

WORKER = "research/math-fleet/workers/w868"
NATIVE = "research/lefttosolve/Erdos595.erdos_595/w868/native"
OLD_HEAD = "072479b1b466a1118e234f51c2b2176a61290d91"
OLD_RUN, OLD_JOB = 47989204283, 147217046290
ARTIFACTS = {
    "receipts": (16158376217, "d18366e42ad07f2bd7d7ea297bb954da9c623056f7bb2e5b7cb3ab64f8b54457"),
    "objects": (16157682511, "0adc764e22a450458a30b8aedf620331d1143f84781a58c45f9ba9f2d33732fe"),
}
FAILED_INTERVALS = [(31,32),(38,39),(40,41),(93,94),(173,174),(878,879),
                    (892,893),(1091,1092),(1098,1099),(1099,1100),
                    (1294,1308),(1940,1941),(2924,2925)]
FAILED = {f"W868Draft.NineWordBatch{lo}To{hi}" for lo, hi in FAILED_INTERVALS}
ANCHOR = b"set_option maxRecDepth 8192\n"
REPAIR = ANCHOR + b"set_option synthInstance.maxSize 2048\nset_option synthInstance.maxHeartbeats 200000\n"


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_bytes(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as dst:
        dst.write(data)


def unique_zip(path, expected):
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    require(digest == expected, "Artifact ZIP digest mismatch: " + str(path))
    z = zipfile.ZipFile(path)
    require(len(z.namelist()) == len(set(z.namelist())), "Duplicate ZIP path")
    return z


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--evidence", type=Path, required=True)
    p.add_argument("--receipts-zip", type=Path, required=True)
    p.add_argument("--objects-zip", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    repo = args.evidence.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    # Use the exact ordinary checker and strict receipt validator from the
    # original source, authenticated against the immutable old Git tree.
    import importlib.util
    def load(rel, name):
        path = repo / rel
        old = subprocess.check_output(["git", "show", OLD_HEAD + ":" + rel], cwd=repo)
        require(path.read_bytes() == old, "Original checker source changed: " + rel)
        spec = importlib.util.spec_from_file_location(name, path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module
    checker = load(WORKER + "/ci/hosted_modules.py", "w868_checker")
    shards = load(WORKER + "/experiments/nine_word_shards.py", "w868_shards")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    require(head == os.environ.get("GITHUB_SHA", head), "Wrong recovery checkout")
    audit = json.loads((repo / NATIVE / "hosted-job-147217046290-audit.json").read_bytes())
    log_digests = {r["module"]: r["sha256"] for r in audit["embedded_receipt_digests"]}
    require(len(log_digests) == 321, "Wrong original receipt inventory")
    old_r = unique_zip(args.receipts_zip, ARTIFACTS["receipts"][1])
    old_o = unique_zip(args.objects_zip, ARTIFACTS["objects"][1])
    manifest_raw = old_r.read("campaign/shard-manifest.json")
    require(manifest_raw == old_r.read("receipts/input-manifest.json"), "Original manifest copies differ")
    manifest = json.loads(manifest_raw)
    rows = {r["module"]: r for r in manifest["modules"]}
    require(len(rows) == len(manifest["modules"]) == len(log_digests)
            and set(rows) == set(log_digests), "Original module inventory mismatch")
    require(manifest["target_modules"] == ["W868Draft.NineShard0To3137"]
            and manifest["generated_root"] == "." and "mathlib" not in manifest,
            "Unexpected original quarter manifest")
    require(rows["W868Draft.NineCatalogueData"]["sha256"] == shards.TABLE_MODULE, "Wrong packed table")
    old_run = json.loads(old_r.read("receipts/run.json"))
    old_summary = json.loads(old_r.read("receipts/summary.json"))
    require(old_run["git_head"] == OLD_HEAD and old_run["manifest_sha256"] == sha(manifest_raw)
            and old_run["driver_sha256"] == sha((repo / WORKER / "ci/hosted_modules.py").read_bytes())
            and old_run["compiler"]["commit"] == shards.COMPILER
            and old_run["compiler"]["toolchain"] == shards.TOOLCHAIN
            and not old_run["mathlib_used"], "Original preflight mismatch")
    require(old_summary["expected_modules"] == 321 and old_summary["completed_modules"] == 321
            and old_summary["passed_modules"] == 260 and not old_summary["passed"],
            "Wrong original partial result")
    campaign = json.loads(old_r.read("campaign/campaign.json"))
    require(campaign["evidence_commit"] == OLD_HEAD and campaign["source_generation_complete"]
            and {i["sha256"] for i in campaign["inputs"]} == {shards.CERTIFICATE, shards.TABLE}
            and campaign["table_module_sha256"] == shards.TABLE_MODULE
            and sha(old_r.read("interval-plan.json")) == shards.PLAN,
            "Original proof corpus mismatch")
    for name, data in (("original-manifest.json", manifest_raw),
                       ("original-run.json", old_r.read("receipts/run.json")),
                       ("original-summary.json", old_r.read("receipts/summary.json")),
                       ("original-campaign.json", old_r.read("campaign/campaign.json")),
                       ("original-interval-plan.json", old_r.read("interval-plan.json"))):
        write_bytes(out / name, data)

    original = {}
    repairs = {}
    original_sources = {}
    for name, row in rows.items():
        rel = shards.module_rel(name).with_suffix(".lean")
        require(row["source_path"] == "sources/" + str(rel), "Unexpected staged source path")
        raw = old_o.read(str(rel))
        require(sha(raw) == row["sha256"], "Original source digest mismatch: " + name)
        original_sources[name] = row["sha256"]
        stem = name.replace(".", "-")
        receipt_raw = old_r.read("receipts/" + stem + ".json")
        require(sha(receipt_raw) == log_digests[name], "Receipt differs from raw original job log: " + name)
        receipt = json.loads(receipt_raw)
        require(receipt["module"] == name and receipt["git_head"] == OLD_HEAD
                and receipt["source"]["sha256"] == row["sha256"]
                and receipt["source"]["source_commit"] == row["source_commit"],
                "Original receipt source/provenance mismatch: " + name)
        require(receipt["status"] in ("PASSED", "FAILED", "BLOCKED")
                and receipt["passed"] == (receipt["status"] == "PASSED"), "Incomplete receipt")
        original[name] = receipt
        write_bytes(out / "prior" / "receipts" / (stem + ".json"), receipt_raw)
        if receipt["status"] != "BLOCKED":
            stdout = old_r.read("receipts/" + stem + ".stdout")
            require(sha(stdout) == receipt["stdout_sha256"], "Original stdout changed: " + name)
            write_bytes(out / "prior" / "receipts" / (stem + ".stdout"), stdout)
        if receipt["status"] == "PASSED":
            shards.validate_receipt(checker, receipt, name, row, OLD_HEAD, stdout)
        if receipt["status"] == "FAILED":
            require(name in FAILED and "failed to synthesize" in stdout.decode("utf-8")
                    and raw.count(ANCHOR) == 1
                    and b"set_option synthInstance." not in raw, "Unexpected failure/source: " + name)
            repaired = raw.replace(ANCHOR, REPAIR, 1)
            require(checker.source_metadata(raw) == checker.source_metadata(repaired),
                    "Repair changed import or axiom inventory")
            repairs[name] = {"old_sha256": sha(raw), "new_sha256": sha(repaired)}
            write_bytes(out / "prior" / "sources" / rel, raw)
            raw = repaired
            row["sha256"] = sha(raw)
            row["source_commit"] = head
        write_bytes(out / row["source_path"], raw)
    require(set(repairs) == FAILED, "Wrong failed leaf set")
    require(sum(r["passed"] for r in original.values()) == 260, "Wrong reusable module count")
    require(sum(r["status"] == "BLOCKED" for r in original.values()) == 48, "Wrong blocked module count")
    manifest["recovery"] = {"original_head": OLD_HEAD, "original_run": OLD_RUN,
                            "original_job": OLD_JOB, "recovery_commit": head,
                            "artifacts": ARTIFACTS, "repairs": repairs}
    mp = out / "repaired-manifest.json"
    checker.write_json(mp, manifest)
    sources = checker.load_sources(manifest, mp, repo)
    require(all(not original[s["module"]]["passed"]
                or all(original[d]["passed"] for d in s["dependencies"]) for s in sources),
            "A supposedly reusable object depends on an unsuccessful module")

    work = out / "kernel-project"
    objects = work / ".lake/build/lib/lean"
    objects.mkdir(parents=True)
    receipts = out / "new-receipts"
    receipts.mkdir()
    (work / "lean-toolchain").write_text(shards.TOOLCHAIN + "\n")
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\n\npackage w868_core_checks where\n"
        "  leanOptions := #[\n    ⟨" + chr(96) + "autoImplicit, false⟩,\n    ⟨" + chr(96) +
        "warningAsError, true⟩]\n\nlean_lib W868Draft\n", encoding="utf-8")
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = str(objects)
    env["ELAN_TOOLCHAIN"] = shards.TOOLCHAIN
    version_path, hash_path = receipts / "lean-version.stdout", receipts / "lean-githash.stdout"
    shards.run(["lake", "env", "lean", "--version"], work, version_path, checker, env)
    shards.run(["lake", "env", "lean", "--githash"], work, hash_path, checker, env)
    compiler = {"version": version_path.read_text().strip(), "commit": hash_path.read_text().strip(),
                "toolchain": shards.TOOLCHAIN}
    require(compiler["commit"] == shards.COMPILER and re.search(r"\bversion 4\.33\.1(?:,|\s|\))", compiler["version"]),
            "Recovery compiler is not pinned")
    machine = {"system": platform.system(), "release": platform.release(),
               "machine": platform.machine(), "python": platform.python_version()}
    require(all(machine[f] == old_run["platform"][f] for f in ("system","machine")),
            "Recovery binary platform differs")
    run_info = {"git_head": head, "compiler": compiler, "platform": machine,
                "mathlib_used": False, "driver_sha256": old_run["driver_sha256"],
                "manifest_sha256": sha(mp.read_bytes()), "original_run": OLD_RUN, "original_job": OLD_JOB}
    checker.write_json(receipts / "run.json", run_info)
    results, reused_objects = {}, {}
    for source in sources:
        name = source["module"]
        rel = shards.module_rel(name).with_suffix(".lean")
        stage = work / rel
        write_bytes(stage, source["data"])
        source["staged_path"] = stage
        source["staged_relative_path"] = str(rel)
        v = original[name]
        if not v["passed"]:
            continue
        # Copy only individually verified objects from passing modules. Never
        # import an object from a failed or blocked receipt.
        expected = {Path(c["path"]).name: c for c in v["compiled_artifacts"]}
        require(len(expected) == len(v["compiled_artifacts"]) and rel.with_suffix(".olean").name in expected,
                "Missing public object or duplicate object inventory: " + name)
        for suffix in shards.SUFFIXES:
            obj_rel = rel.with_suffix(suffix)
            if obj_rel.name not in expected:
                continue
            meta = expected.pop(obj_rel.name)
            member = ".lake/build/lib/lean/" + str(obj_rel)
            data = old_o.read(member)
            require(len(data) == meta["bytes"] and sha(data) == meta["sha256"],
                    "Object digest mismatch: " + member)
            target = objects / obj_rel
            write_bytes(target, data)
            reused_objects[str(obj_rel)] = meta["sha256"]
        require(not expected, "Unexpected old compiler object types: " + name)
        results[name] = v
    old_r.close()
    old_o.close()
    checker.write_json(out / "recovery-preflight.json", {"original_head": OLD_HEAD,
        "original_run": OLD_RUN, "original_job": OLD_JOB, "artifacts": ARTIFACTS,
        "recovery_commit": head, "compiler": compiler, "reused_modules": len(results),
        "reused_objects": reused_objects, "original_sources": original_sources, "repairs": repairs})
    pending = [s for s in sources if s["module"] not in results]
    running = {}

    def record(result):
        name = result["module"]
        results[name] = result
        rp = receipts / (name.replace(".", "-") + ".json")
        raw = rp.read_text(encoding="utf-8")
        checker.emit_record("W868_RECOVERY_RECEIPT", {"module": name, "receipt_sha256": sha(raw.encode()),
                                                        "receipt_json": raw})
        checker.write_json(out / "recovery-progress.json", {"reused": 260,
            "passed": sum(r["passed"] for r in results.values()),
            "completed": len(results), "total": len(sources),
            "new_results": {n: r["status"] for n, r in results.items() if not original[n]["passed"]}})

    with ThreadPoolExecutor(max_workers=4) as pool:
        while pending or running:
            progressed = False
            for s in list(pending):
                deps = s["dependencies"]
                if not all(d in results for d in deps):
                    continue
                blocked = [d for d in deps if not results[d]["passed"]]
                if blocked:
                    record(checker.check_module(s, work, receipts, env, run_info, blocked))
                elif len(running) < 4:
                    f = pool.submit(checker.check_module, s, work, receipts, env, run_info, [])
                    running[f] = s
                else:
                    continue
                pending.remove(s)
                progressed = True
            if running:
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for f in done:
                    running.pop(f)
                    record(f.result())
            elif pending and not progressed:
                raise RuntimeError("No runnable recovery module")
    require(len(results) == len(sources) and all(r["passed"] for r in results.values()),
            "Quarter still has failed or blocked modules")
    for s in sources:
        name = s["module"]
        if original[name]["passed"]:
            continue
        raw = (receipts / (name.replace(".", "-") + ".stdout")).read_bytes()
        shards.validate_receipt(checker, results[name], name, s, head, raw)
        for meta in results[name]["compiled_artifacts"]:
            path = objects / shards.module_rel(name).parent / Path(meta["path"]).name
            require(path.stat().st_size == meta["bytes"] and shards.file_sha(path) == meta["sha256"],
                    "Recovered object changed: " + str(path))
    root = shards.expect_root("production-four", "q0")
    require(rows[root["module"]]["expected_declarations"] == [root["theorem"]], "Wrong quarter root theorem")
    probe = "import " + root["module"] + "\n\nexample " + root["type"] + " := " + root["theorem"] + \
        " k lower upper\n\n#print axioms " + root["theorem"] + "\n"
    check = shards.compile_one(checker, work, objects, receipts, env, "W868Draft.NineQ0RecoveryProbe",
                               probe, [root["theorem"]], compiler, head)
    for rel, digest in reused_objects.items():
        require(shards.file_sha(objects / rel) == digest, "Reused object changed during recovery: " + rel)
    result = {"status": "RECOVERED_Q0_KERNEL_VERIFIED", "interval": [0,3137],
              "root": root, "compiler": compiler, "old_head": OLD_HEAD, "recovery_head": head,
              "old_artifacts": ARTIFACTS, "reused_modules": 260, "recompiled_modules": len(sources)-260,
              "ordinary_import_receipt": check, "full_numeric_catalogue_verified": False,
              "graph_result_verified": False}
    checker.write_json(out / "recovered-quarter.json", result)
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
