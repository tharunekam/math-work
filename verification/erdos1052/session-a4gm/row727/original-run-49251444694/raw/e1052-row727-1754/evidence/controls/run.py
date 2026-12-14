#!/usr/bin/env python3
"""Inert hosted adapter for exact E1052 row727; frozen Row607 verifier is unchanged."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

SESSION = "sess-20261214-0557-1754"
BASELINE = "32049b3a952a5d78df0eb3d8497e9c4c9f778a66"
GENERATION = "42ba8c49f05e34655ab3630cf9f9aa971e715255"
VERIFIER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
RELEASE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RELEASE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MARKER = "E1052_EXPORT_JSON "
MIB, SECONDS = 3500, 300

def need(value, message):
    if not value:
        raise ValueError(message)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def pin(path, spec):
    need(path.is_file() and not path.is_symlink(), "Missing regular input: " + str(path))
    data = path.read_bytes()
    got = identity(data)
    need(all(got[k] == spec[k] for k in got if k in spec), "Input identity differs: " + str(path))
    need("sha256" in spec and "bytes" in spec, "Unpinned input")
    return data

def tracked(root, path):
    target = root / path
    need(target.resolve().is_relative_to(root) and ".." not in Path(path).parts,
         "Unsafe repository path")
    data = target.read_bytes()
    committed = subprocess.check_output(["git", "-C", str(root), "show", "HEAD:" + path])
    need(committed == data, "Input differs from immutable Git tree: " + path)
    return target

def revision(root):
    return subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()

def normalized(text):
    return " ".join(text.split())

def signatures(data, suffix=""):
    text = data.decode("utf-8")
    pattern = r"(?ms)^theorem (position|accepted|closed)" + re.escape(suffix) + r"\s*:\s*(.*?)\s*:="
    matches = re.findall(pattern, text)
    need(len(matches) == 3 and {n for n, _ in matches} == {"position", "accepted", "closed"},
         "Missing/duplicate literal endpoint declarations")
    return {name: normalized(typ) for name, typ in matches}

def reject_proof_strings(text):
    depth, line, i = 0, False, 0
    while i < len(text):
        pair, char = text[i:i+2], text[i]
        if line:
            if char == "\n": line = False
        elif depth:
            if pair == "/-": depth += 1; i += 1
            elif pair == "-/": depth -= 1; i += 1
        elif pair == "--": line = True; i += 1
        elif pair == "/-": depth = 1; i += 1
        elif char == '"':
            raise ValueError("String literal in generated proof source")
        i += 1
    need(depth == 0, "Unterminated proof comment")

def runtime_manifest(sdk):
    files = []
    for path in sorted(sdk.rglob("*")):
        if path.name == "runtime-manifest.json":
            continue
        rel = str(path.relative_to(sdk))
        need(path.resolve().is_relative_to(sdk), "Official runtime symlink escapes installation")
        if path.is_symlink():
            files.append({"path": rel, "kind": "symlink", "target": os.readlink(path)})
        elif path.is_file():
            digest = hashlib.sha256()
            with path.open("rb") as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""): digest.update(block)
            files.append({"path": rel, "kind": "file", "bytes": path.stat().st_size,
                          "sha256": digest.hexdigest()})
    return {"schema_version": 1, "toolchain": "leanprover/lean4:v4.33.1",
            "compiler_commit": COMMIT, "release_sha256": RELEASE_SHA,
            "release_url": RELEASE_URL, "files": files}

def export_logs(evidence, paths, row):
    files = []
    for path in sorted(set(paths)):
        if not path.is_file() or path.is_symlink():
            continue
        data = path.read_bytes()
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            raise ValueError("Nontext export requested: " + str(path))
        rel = str(path.relative_to(evidence))
        pieces = [text[i:i+3072] for i in range(0, len(text), 3072)] or [""]
        record = {"kind": "file", "row": row, "path": rel, **identity(data), "chunks": len(pieces)}
        print(MARKER + json.dumps(record, ensure_ascii=True), flush=True)
        for index, piece in enumerate(pieces):
            print(MARKER + json.dumps({"kind": "chunk", "row": row, "path": rel,
                  "index": index, "text": piece}, ensure_ascii=True), flush=True)
        files.append(record)
    save(evidence / "log-export-manifest.json", {"row": row, "files": files, "complete": True})
    print(MARKER + json.dumps({"kind": "complete", "row": row, "files": files},
                             ensure_ascii=True), flush=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--request", type=Path, required=True)
    p.add_argument("--checkout", type=Path, required=True)
    p.add_argument("--baseline", type=Path, required=True)
    p.add_argument("--generation", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--row", type=int, choices=[727], required=True)
    args = p.parse_args()
    need(sys.flags.optimize == 0, "Python assertions must not be optimized away")
    request_bytes = args.request.read_bytes()
    request = json.loads(request_bytes)
    need(request["schema"] == "e1052-row727-hosted-v1" and request["session"] == SESSION,
         "Wrong hosted request")
    if request["enabled"] is not True:
        print(json.dumps({"status": "DISABLED_UNEXECUTED", "row": args.row}))
        return 2
    checkout, baseline, generation = [x.resolve() for x in
                                     (args.checkout, args.baseline, args.generation)]
    need(revision(checkout) == os.environ["GITHUB_SHA"], "Wrong executing Actions checkout")
    need(revision(baseline) == BASELINE and revision(generation) == GENERATION, "Wrong immutable source checkout")
    need(request["baseline_commit"] == BASELINE and request["generation_commit"] == GENERATION,
         "Changed frozen source commits")
    work = args.work.resolve()
    need(not work.exists(), "Work directory must be fresh")
    evidence = work / "evidence"
    evidence.mkdir(parents=True)
    result = {"schema": "e1052-row-hosted-receipt-v1", "session": SESSION, "row": args.row,
              "status": "failed", "failure": None, "started_utc": datetime.now(timezone.utc).isoformat(),
              "github_run_id": os.environ["GITHUB_RUN_ID"], "github_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
              "github_sha": os.environ["GITHUB_SHA"], "generator_output_is_untrusted": True,
              "registered_h3_proved": False, "stock_checker_verdict": None, "publication_performed": False,
              "new_git_writes": False, "artifact_archive_independently_authenticated": False,
              "native_objects_independently_downloaded": False,
              "independent_result_review": "PENDING_AFTER_ACTUAL_RUN"}
    exports, pinned = [], []
    try:
        controls = evidence / "controls"
        controls.mkdir()
        result["controls"] = []
        for path in (args.request.resolve(), Path(__file__).resolve(),
                     checkout / request["workflow_path"]):
            rel = str(path.relative_to(checkout))
            need(tracked(checkout, rel).read_bytes() == path.read_bytes(), "Uncommitted control")
            dest = controls / path.name
            dest.write_bytes(path.read_bytes())
            pinned.append((path, identity(path.read_bytes())))
            result["controls"].append({"path": rel, **identity(path.read_bytes())})
        verifier_spec = request["verifier"]
        verifier = tracked(baseline, verifier_spec["path"])
        verifier_bytes = pin(verifier, verifier_spec)
        need(hashlib.sha256(verifier_bytes).hexdigest() == VERIFIER_SHA, "Accepted verifier changed")
        (controls / "frozen-verify.py").write_bytes(verifier_bytes)
        pinned.append((verifier, identity(verifier_bytes)))
        result["accepted_verifier"] = {"source_commit": BASELINE, "path": verifier_spec["path"], **identity(verifier_bytes)}
        loader = importlib.util.spec_from_file_location("frozen_e1052_verifier", verifier)
        H = importlib.util.module_from_spec(loader)
        loader.loader.exec_module(H)
        claim_file = tracked(generation, request["claim"]["source_path"])
        claim_bytes = pin(claim_file, request["claim"])
        claim = json.loads(claim_bytes)
        (controls / "claim-and-inputs.json").write_bytes(claim_bytes)
        pinned.append((claim_file, identity(claim_bytes)))
        need(len(request["rows"]) == 1, "Expected only the owned row727")
        row = request["rows"][0]
        target = claim["target"]
        need(row["row"] == target["packet_index"] == args.row == 727, "Wrong singular claimed target")
        need((row["mode"], row["base"], row["table_index"], row["exponent"], row["certificate"]) ==
             (target["mode"], target["base"], target["original_table_index"],
              target["exponent"], target["full_certificate"]), "Request differs from the owned original claim")
        need((row["row"], row["mode"], row["base"], row["table_index"], row["exponent"],
              row["actions"], row["segments"], row["fuel"], row["cutoff"]) ==
             (727, "ordinary", 17569, 547, 53, 879, 28, 32, 2251799813685248),
             "Changed original row boundary")
        need(row["actions"] == target["encoded_actions"]
             and row["segments"] == claim["expected_segments_planning"]
             and row["cutoff"] == 2 ** target["cutoff_power"], "Changed claimed segmentation inputs")
        for name in ("LEAN_PATH", "LEAN_SYSROOT", "PYTHONOPTIMIZE"):
            need(not os.environ.get(name), "Unexpected inherited verification environment")
        environment = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                       "TMPDIR": str(work / "tmp")}
        (work / "tmp").mkdir()
        bootstrap = evidence / "bootstrap"
        bootstrap.mkdir()
        recorder = H.Recorder(bootstrap, work, environment, MIB)
        archive = work / "lean.tar.zst"
        recorder.run("download-official-lean",
                     ["curl", "-fL", "--retry", "3", "--connect-timeout", "30",
                      "--max-time", "290", "-o", str(archive), RELEASE_URL], SECONDS)
        need(H.file_digest(archive) == RELEASE_SHA, "Official Lean archive SHA-256 mismatch")
        result["release_archive"] = {"bytes": archive.stat().st_size, "sha256": RELEASE_SHA, "url": RELEASE_URL}
        recorder.run("extract-official-lean", ["tar", "--zstd", "-xf", str(archive), "-C", str(work)], SECONDS)
        sdk = work / "lean-4.33.1-linux"
        manifest = runtime_manifest(sdk)
        runtime_file = sdk / "runtime-manifest.json"
        save(runtime_file, manifest)
        (bootstrap / "runtime-manifest.json").write_bytes(runtime_file.read_bytes())
        result["runtime_manifest"] = identity(runtime_file.read_bytes())
        result["runtime_before_generation"] = H.check_runtime(sdk, manifest)
        version_entry = recorder.run("compiler-version-before-generation", [str(sdk / "bin/lean"), "--version"], 30)
        version = recorder.text(version_entry, "stdout").strip()
        need("version 4.33.1," in version and ("commit " + COMMIT) in version,
             "Wrong compiler version before generation")
        need(not recorder.text(version_entry, "stderr"), "Compiler version emitted stderr")
        result["compiler_version"] = version
        archive.unlink()
        source = work / "generation-project"
        source.mkdir()
        original_spec = row["original"]
        original = tracked(generation, original_spec["source_path"])
        original_bytes = pin(original, original_spec)
        originals = source / "original"
        originals.mkdir()
        original_target = originals / Path(original_spec["source_path"]).name
        original_target.write_bytes(original_bytes)
        pinned.append((original, identity(original_bytes)))
        dependency_rows = []
        for dep in request["dependencies"]:
            src = tracked(baseline, dep["source_path"])
            data = pin(src, dep)
            dst = source / dep["destination"]
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
            pinned.append((src, identity(data)))
            dependency_rows.append({"path": dep["destination"], "module": dep["module"], **identity(data)})
        for kind in ("generator", "emitter"):
            spec = row[kind]
            src = tracked(generation, spec["source_path"])
            data = pin(src, spec)
            (source / spec["destination"]).write_bytes(data)
            (controls / spec["destination"]).write_bytes(data)
            pinned.append((src, identity(data)))
        generation_evidence = evidence / "generation"
        generation_evidence.mkdir()
        gen_env = dict(environment, PATH=str(sdk / "bin") + ":/usr/bin:/bin", LEAN_PATH=str(source))
        generation_recorder = H.Recorder(generation_evidence, source, gen_env, MIB)
        strict = [str(sdk / "bin/lean"), "--trust=0", "-j1", "-DElab.async=false",
                  "-DwarningAsError=true", "-M3500"]
        for dep in dependency_rows:
            cmd = generation_recorder.run("generation-dependency-" + dep["module"],
                     strict + ["-o", str(Path(dep["path"]).with_suffix(".olean")), dep["path"]], SECONDS)
            need(not generation_recorder.text(cmd, "stdout") and not generation_recorder.text(cmd, "stderr"),
                 "Generation dependency emitted diagnostics")
        generation_recorder.run("untrusted-cursor-generator",
                               strict + ["--run", row["generator"]["destination"]], SECONDS)
        generation_recorder.run("untrusted-source-emitter",
                               [sys.executable, "-I", row["emitter"]["destination"]], SECONDS)
        generated = json.loads((source / row["generated_manifest"]).read_text())
        need(generated["original_manifest_index"] == row["row"]
             and generated["original_position"] == row["table_index"]
             and generated["original_source_sha256"] == identity(original_bytes)["sha256"]
             and generated["exact_actions"] == row["actions"]
             and generated["segments"] == 28 and generated["segment_fuel"] == 32,
             "Generated manifest differs from original row")
        namespace = "E1052Session1754.Row" + str(args.row)
        module_root = "lemmas." + namespace
        module_names = ["Cursors"] + [f"Segment{i:02}" for i in range(28)] + ["Final"]
        module_paths = [n.replace(".", "/") + ".lean" for n in
                        (module_root + "." + suffix for suffix in module_names)]
        actual = {str(f.relative_to(source)) for f in (source / row["proof_directory"]).rglob("*.lean")}
        need(actual == set(module_paths), "Unexpected generated proof module inventory")
        need([f["path"] for f in generated["files"]] == module_paths, "Generated manifest path order differs")
        sources = list(dependency_rows)
        for index, rel in enumerate(module_paths):
            data = (source / rel).read_bytes()
            need(0 < len(data) <= 524288, "Generated proof source exceeds original cap")
            need(identity(data)["sha256"] == generated["files"][index]["sha256"], "Generated manifest source differs")
            reject_proof_strings(data.decode())
            sources.append({"path": rel, "module": rel[:-5].replace("/", "."), **identity(data)})
            dest = evidence / "source-new" / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            exports.append(dest)
        need(signatures((source / module_paths[-1]).read_bytes()) == signatures(original_bytes),
             "Generated final theorem types differ from original literals")
        contract_spec = row["contract"]
        contract_file = tracked(checkout, contract_spec["source_path"])
        contract_bytes = pin(contract_file, contract_spec)
        need(signatures(contract_bytes, "_exact") == signatures(original_bytes),
             "Independent literal contract differs from original types")
        for name in ("position", "accepted", "closed"):
            need(re.search(r":=\s*" + re.escape(namespace + "." + name) + r"\s*(?:\n|$)",
                           contract_bytes.decode()) is not None, "Independent contract uses an unexpected witness")
        contract_path = source / contract_spec["destination"]
        contract_path.parent.mkdir(parents=True)
        contract_path.write_bytes(contract_bytes)
        sources.append({"path": contract_spec["destination"], "module": contract_spec["module"], **identity(contract_bytes)})
        contract_copy = evidence / "source-new" / contract_spec["destination"]
        contract_copy.parent.mkdir(parents=True)
        contract_copy.write_bytes(contract_bytes)
        exports.append(contract_copy)
        pinned.append((contract_file, identity(contract_bytes)))
        targets = list(request["dependency_axiom_targets"])
        targets += [namespace + "." + name for name in
                    ["initial", "cutoff_exact"] + [f"segment{i:02}" for i in range(28)] +
                    ["residual_closed", "position", "accepted", "closed"]]
        targets += [namespace + "Review." + name + "_exact" for name in ("position", "accepted", "closed")]
        proof_manifest = {"schema_version": 1, "session_id": SESSION, "claim_commit": request["claim_commit"],
                          "source_commit": None, "generator_source_commit": GENERATION,
                          "generated_sources_status": "RUN_GENERATED_NOT_YET_COMMITTED",
                          "original_source_commit": request["original_commit"],
                          "scope": f"Original E1052 row{args.row} only; exact position/accepted/closed literals, no premises.",
                          "contract_module": contract_spec["module"], "sources": sources,
                          "inputs": [{"path": str(original_target.relative_to(source)), **identity(original_bytes)}],
                          "axiom_targets": targets}
        need(len(sources) == 34 and len(targets) == 51, "Changed per-row proof/audit inventory")
        source_manifest = source / "source-manifest.json"
        save(source_manifest, proof_manifest)
        (evidence / "source-manifest.json").write_bytes(source_manifest.read_bytes())
        for filename in (row["cursor_output"], row["generated_manifest"]):
            dst = evidence / filename
            dst.write_bytes((source / filename).read_bytes())
            exports.append(dst)
        proof_output = evidence / "proof"
        argv = [sys.executable, "-I", str(verifier), "--source-root", str(source),
                "--manifest", str(source_manifest), "--manifest-sha256", H.file_digest(source_manifest),
                "--toolchain", str(sdk), "--runtime-manifest", str(runtime_file),
                "--runtime-manifest-sha256", H.file_digest(runtime_file), "--output", str(proof_output),
                "--memory-mib", "3500", "--compile-seconds", "300", "--kernel-seconds", "300"]
        invocation = {"argv": argv, "cwd": str(work), "started_utc": datetime.now(timezone.utc).isoformat(),
                      "complete": False, "per_child_limits_enforced_by_frozen_verifier": True}
        save(evidence / "proof-invocation.json", invocation)
        with (evidence / "proof-wrapper.stdout").open("wb") as out, (evidence / "proof-wrapper.stderr").open("wb") as err:
            proc = subprocess.run(argv, cwd=work, env=gen_env, stdin=subprocess.DEVNULL, stdout=out, stderr=err)
        invocation.update(complete=True, exit_code=proc.returncode,
                          finished_utc=datetime.now(timezone.utc).isoformat(),
                          stdout=identity((evidence / "proof-wrapper.stdout").read_bytes()),
                          stderr=identity((evidence / "proof-wrapper.stderr").read_bytes()))
        save(evidence / "proof-invocation.json", invocation)
        need(proc.returncode == 0, "Frozen proof verifier failed")
        proof_result = json.loads((proof_output / "result.json").read_text())
        need(proof_result["status"] == "passed" and proof_result["commands_total"] == 71
             and proof_result["commands_passed"] == 71 and len(proof_result["axiom_reports"]) == 51,
             "Incomplete original native proof gate")
        for path, expected in pinned:
            need(identity(path.read_bytes()) == expected, "Pinned control/source changed during run")
        result.update(status="passed", exact_literal_contracts=3, proof_modules=34,
                      axiom_audit_modules=1, proof_commands=71, named_axiom_reports=51,
                      literal_contracts=signatures(original_bytes),
                      proof_result=identity((proof_output / "result.json").read_bytes()))
    except BaseException as error:
        result["failure"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        if result["status"] != "passed":
            generation_root = work / "generation-project"
            partial = [generation_root / (f"row{args.row}" + suffix)
                       for suffix in ("-cursors.json", "-generated-manifest.json")]
            proof_root = generation_root / "lemmas" / "E1052Session1754" / f"Row{args.row}"
            if proof_root.is_dir() and not proof_root.is_symlink():
                partial += sorted(proof_root.rglob("*.lean"))
            result["unverified_failure_outputs"] = []
            for source_file in partial:
                if (source_file.is_file() and not source_file.is_symlink()
                        and source_file.resolve().is_relative_to(generation_root)):
                    relative = source_file.relative_to(generation_root)
                    destination = evidence / "generation-unverified" / relative
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    data = source_file.read_bytes()
                    destination.write_bytes(data)
                    exports.append(destination)
                    result["unverified_failure_outputs"].append({"path": str(relative), **identity(data)})
        result["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save(evidence / "hosted-result.json", result)
        exports += [evidence / "hosted-result.json", evidence / "source-manifest.json",
                    evidence / "proof-invocation.json", evidence / "proof-wrapper.stdout", evidence / "proof-wrapper.stderr"]
        for sub in ("bootstrap", "generation", "proof"):
            exports += [evidence / sub / name for name in ("commands.json", "result.json", "source-manifest.json")]
            logs = evidence / sub / "logs"
            if logs.exists():
                exports += [p for p in logs.iterdir() if p.name.endswith((".stdout", ".stderr"))]
        audit = evidence / "proof/project/VerificationAxiomAudit.lean"
        if audit.exists(): exports.append(audit)
        export_logs(evidence, exports, args.row)
        print(json.dumps({"status": result["status"], "row": args.row, "failure": result["failure"]}), flush=True)
    return 0 if result["status"] == "passed" else 1

if __name__ == "__main__":
    raise SystemExit(main())
