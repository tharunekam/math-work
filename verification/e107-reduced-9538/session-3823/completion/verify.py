#!/usr/bin/env python3
"""Portable strict source-bound verification of the prior 182 semantic cases.

prepare stages exact sources; check compiles, checks named axioms, replays every
new object, and freshly replays the independent literal contract. No downloads,
remote writes, source edits, or claim of official registered-target acceptance.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return sha(path.read_bytes())


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def put(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def names_for(row):
    module = row["module"]
    if module == "CopyCore" or module == "CopyBatch" or re.fullmatch(r"Copy[0-9]+", module):
        namespace = "E107Copy91"
    elif module in ["Symbolic", "Bridge"] or re.fullmatch(r"Block[0-9]+", module):
        namespace = "OMA.E107CompactProof"
    elif module.endswith("ComplementContract"):
        namespace = "E107SemanticAssembly3823.ComplementContract"
    elif module.startswith("lemmas.E107SemanticAssembly3823."):
        namespace = "E107SemanticAssembly3823"
    else:
        namespace = ""
    return [n if "." in n else namespace + "." + n for n in row["inline_reports"]]


def validate_sources(config, work):
    result = []
    for row in config["sources"]:
        path = work / (row["module"].replace(".", "/") + ".lean")
        data = path.read_bytes()
        assert len(data) == row["bytes"] and sha(data) == row["sha256"], row["module"]
        assert blob(data) == row["git_blob"], row["module"]
        assert re.findall(r"^import\s+(\S+)\s*$", data.decode(), re.M) == row["imports"]
        result.append({"module": row["module"], "sha256": sha(data), "bytes": len(data)})
    return result


def validate_base(config, repo, base):
    if base is None:
        return []
    bound = []
    for row in config["sources"]:
        if row["group"] != "common":
            continue
        name = row["module"]
        source = base / (name + ".lean")
        obj = base / (name + ".olean")
        receipt = repo / "verification/e107-reduced-9538/session-3823/residual/modules" / (name + ".json")
        r = json.loads(receipt.read_text())
        assert r["status"] == "PASS" and r["module"] == name
        assert file_hash(source) == row["sha256"] == r["source"]["sha256"]
        assert r["source"]["git_blob"] == row["git_blob"]
        assert file_hash(obj) == r["object"]["sha256"]
        assert [c["phase"] for c in r["commands"]] == ["compile", "kernel"]
        for command in r["commands"]:
            assert command["exit"] == 0
            for stream in ["stdout", "stderr"]:
                p = Path(command[stream]["path"])
                assert p.is_file() and file_hash(p) == command[stream]["sha256"]
            assert Path(command["stderr"]["path"]).read_bytes() == b""
        bound.append({"module": name, "source_sha256": file_hash(source),
                      "object_sha256": file_hash(obj), "receipt": str(receipt),
                      "receipt_sha256": file_hash(receipt)})
    assert len(bound) == config["common_module_count"] == 55
    return bound


def check_sdk(config, sdk):
    binaries = {}
    for name, key in [("lean", "lean_binary_sha256"), ("leanchecker", "leanchecker_binary_sha256")]:
        path = sdk / "bin" / name
        assert file_hash(path) == config[key], (name, file_hash(path))
        binaries[name] = {"path": str(path), "sha256": file_hash(path)}
    version = subprocess.check_output([str(sdk / "bin/lean"), "--version"], text=True)
    assert config["compiler_version"] in version and config["compiler_commit"] in version
    return {"version": version, "binaries": binaries}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["prepare", "check"])
    for name in ["repo", "work", "results", "sdk"]:
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--base", type=Path, help="Reuse exactly the independently verified local 55-module base")
    parser.add_argument("--config", type=Path, default=HERE / "config.json")
    args = parser.parse_args()
    repo, work, results, sdk = [getattr(args, n).resolve() for n in ["repo", "work", "results", "sdk"]]
    base = args.base.resolve() if args.base else None
    config_path = args.config.resolve()
    config = json.loads(config_path.read_text())
    assert config["schema"] == "e107-complement-source-bound-v1"
    assert config["coverage_count"] == 182 and len(set(config["indices"])) == 182
    assert not config["registered_target_acceptance_claimed"]
    assert os.environ.get("OMA_NO_LOCAL_CHECKS", "0") == "0"
    assert not os.environ.get("LEAN_SYSROOT")
    toolchain = check_sdk(config, sdk)
    if args.phase == "prepare":
        assert not work.exists() or not any(work.iterdir()), "work directory must be empty"
        assert not (results / "prepared.json").exists(), "prepare receipt already exists"
        work.mkdir(parents=True, exist_ok=True)
        results.mkdir(parents=True, exist_ok=True)
        seen = {"Init"}
        for row in config["sources"]:
            assert all(x in seen for x in row["imports"]), row["module"]
            seen.add(row["module"])
            if row["source_kind"] == "git":
                data = subprocess.check_output(["git", "show", row["source_ref"] + ":" + row["path"]], cwd=repo)
            else:
                assert row["source_kind"] == "worktree" and row["group"] == "assembly"
                data = (repo / row["path"]).read_bytes()
            assert len(data) == row["bytes"] and sha(data) == row["sha256"]
            assert blob(data) == row["git_blob"]
            target = work / (row["module"].replace(".", "/") + ".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        bound = validate_base(config, repo, base)
        prepared = {"session_id": config["session_id"], "status": "prepared; no new proof acceptance",
                    "created_utc": now(), "config_sha256": file_hash(config_path),
                    "driver_sha256": file_hash(Path(__file__)), "repo": str(repo), "work": str(work),
                    "results": str(results), "sdk": str(sdk), "base": str(base) if base else None,
                    "common_mode": "reuse_verified_source_bound_base" if base else "fresh_compile",
                    "toolchain": toolchain, "staged_sources": validate_sources(config, work),
                    "reused_base_bindings": bound}
        put(results / "prepared.json", prepared)
        print(json.dumps({"status": prepared["status"], "sources": len(config["sources"]),
                          "reused_common_modules": len(bound)}), flush=True)
        return

    prepared = json.loads((results / "prepared.json").read_text())
    assert prepared["config_sha256"] == file_hash(config_path)
    assert prepared["driver_sha256"] == file_hash(Path(__file__))
    assert prepared["work"] == str(work) and prepared["repo"] == str(repo)
    assert prepared["sdk"] == str(sdk) and prepared["base"] == (str(base) if base else None)
    assert prepared["toolchain"] == toolchain
    assert prepared["staged_sources"] == validate_sources(config, work)
    assert prepared["reused_base_bindings"] == validate_base(config, repo, base)
    assert not (results / "receipt.json").exists(), "check receipt already exists; preserve prior attempts"
    env = os.environ.copy()
    env["PATH"] = str(sdk / "bin") + os.pathsep + env.get("PATH", "")
    roots = [work] + ([base] if base else []) + [sdk / "lib/lean"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, roots))
    env["LEAN_SRC_PATH"] = os.pathsep.join(map(str, roots[:-1]))
    streams = results / "streams"
    streams.mkdir()
    record = {"session_id": config["session_id"], "status": "running", "started_utc": now(),
              "scope": "source-coherent prior182 semantic component; no complete990 or official target acceptance",
              "config_sha256": prepared["config_sha256"], "driver_sha256": prepared["driver_sha256"],
              "prepared_sha256": file_hash(results / "prepared.json"), "toolchain": toolchain,
              "environment": {k: env[k] for k in ["LEAN_PATH", "LEAN_SRC_PATH"]},
              "common_mode": prepared["common_mode"], "reused_base_bindings": prepared["reused_base_bindings"],
              "modules": [], "commands": [], "complete990_proved": False,
              "canonical_full_parent_object_imported": False, "official_stock_checker_run": False}

    def save():
        put(results / "receipt.json", record)

    def run(label, command, timeout=1800):
        stdout, stderr = streams / (label + ".stdout"), streams / (label + ".stderr")
        step = {"label": label, "command": command, "cwd": str(work), "started_utc": now(),
                "timeout_seconds": timeout, "status": "running"}
        record["commands"].append(step)
        save()
        start = time.monotonic()
        with stdout.open("wb") as out, stderr.open("wb") as err:
            process = subprocess.Popen(command, cwd=work, env=env, stdout=out, stderr=err, start_new_session=True)
            timed_out = False
            while True:
                pid, status, usage = os.wait4(process.pid, os.WNOHANG)
                if pid:
                    break
                if time.monotonic() - start > timeout:
                    timed_out = True
                    os.killpg(process.pid, signal.SIGKILL)
                    _, status, usage = os.wait4(process.pid, 0)
                    break
                time.sleep(0.1)
            process.returncode = os.waitstatus_to_exitcode(status)
        step.update({"exit_code": process.returncode, "timed_out": timed_out, "finished_utc": now(),
                     "elapsed_seconds": time.monotonic()-start, "max_rss_kib": usage.ru_maxrss,
                     "stdout": str(stdout.relative_to(results)), "stdout_sha256": file_hash(stdout),
                     "stderr": str(stderr.relative_to(results)), "stderr_sha256": file_hash(stderr),
                     "status": "finished"})
        save()
        assert process.returncode == 0 and not timed_out, (label, step)
        assert stderr.read_bytes() == b"", (label, "unexpected stderr")
        return stdout.read_text()

    try:
        save()
        for row in config["sources"]:
            if base and row["group"] == "common":
                continue
            module = row["module"]
            rel = Path(module.replace(".", "/") + ".lean")
            source = work / rel
            assert file_hash(source) == row["sha256"]
            flags = config["compiler_flags"] + (config["new_source_flags"] if row["group"] == "assembly" else [])
            text = run("compile-" + module, [str(sdk / "bin/lean"), "-R", str(work), *flags,
                "-o", str(rel.with_suffix(".olean")), str(rel)])
            actual = []
            for theorem, phrase, body in REPORT.findall(text):
                axioms = [a.strip() for a in body.split(",") if a.strip()]
                assert set(axioms) <= ALLOWED, (theorem, axioms)
                actual.append({"declaration": theorem, "axioms": axioms})
            assert [r["declaration"] for r in actual] == names_for(row), (module, actual, names_for(row))
            assert not REPORT.sub("", text).strip(), (module, "unexpected compiler output", text)
            replay = run("kernel-" + module, [str(sdk / "bin/leanchecker"), "--verbose", module])
            assert replay == "replaying " + module + "\n", (module, replay)
            obj = source.with_suffix(".olean")
            result = {"module": module, "status": "PASS", "source_sha256": file_hash(source),
                      "object_sha256": file_hash(obj), "object_bytes": obj.stat().st_size,
                      "exact_named_axiom_reports": actual}
            record["modules"].append(result)
            save()
            print(json.dumps({"module": module, "status": "PASS", "max_rss_kib": record["commands"][-2]["max_rss_kib"]}), flush=True)
        contract = config["contract"]
        fresh = run("contract-fresh-kernel", [str(sdk / "bin/leanchecker"), "--fresh", "--verbose", contract], timeout=3600)
        assert fresh == "replaying " + contract + " with --fresh\n", fresh
        assert prepared["staged_sources"] == validate_sources(config, work)
        assert prepared["reused_base_bindings"] == validate_base(config, repo, base)
        for row in record["modules"]:
            obj = work / (row["module"].replace(".", "/") + ".olean")
            assert file_hash(obj) == row["object_sha256"]
        assert file_hash(config_path) == prepared["config_sha256"]
        assert file_hash(Path(__file__)) == prepared["driver_sha256"]
        expected = len(config["sources"]) - (55 if base else 0)
        assert len(record["modules"]) == expected
        record.update({"status": "PASS", "finished_utc": now(), "prior182_component_proved": True,
                       "indices": config["indices"], "contract": contract,
                       "independent_literal_contract_fresh_replay": "PASS"})
        save()
        print(json.dumps({"status": "PASS", "prior182_component_proved": True,
                          "receipt_sha256": file_hash(results / "receipt.json")}), flush=True)
    except BaseException as error:
        record.update({"status": "FAILED", "finished_utc": now(), "error": repr(error)})
        save()
        raise


if __name__ == "__main__":
    main()
