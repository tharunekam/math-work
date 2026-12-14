#!/usr/bin/env python3
"""Generate untrusted row data, then verify exact published source snapshots.

Generation and proof verification are distinct modes. Only the unchanged
accepted verifier can produce the bounded Lean/kernel verdict.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as v

HERE = Path(__file__).resolve().parent
SESSION = "sess-20261214-0559-941d"
BASE = "verification/erdos1052/session-941d/rows685-687"
CLAIM = "750055679c04f202218907f2693c43ee73815c13"

def write(path, value):
    v.write_json(path, value)

def pinned(repo, commit, spec):
    v.require(re.fullmatch(r"[0-9a-f]{40}", commit), "Expected exact source commit")
    path = spec["repository_path"]
    v.relative_path(path)
    raw = subprocess.check_output(["git", "show", commit + ":" + path], cwd=repo)
    actual = v.binding(raw)
    for key in ("bytes", "sha256", "git_blob"):
        if key in spec:
            v.require(actual[key] == spec[key], "Pinned source mismatch: " + path)
    return raw

def put(root, relative, raw):
    target = root / v.relative_path(relative)
    target.parent.mkdir(parents=True, exist_ok=True)
    v.require(not target.exists(), "Refusing to overwrite staged file: " + relative)
    target.write_bytes(raw)
    return target

def config(row):
    cfg = json.loads((HERE / "rows.json").read_bytes())[str(row)]
    v.require(cfg["row"] == row and cfg["session_id"] == SESSION, "Wrong row configuration")
    return cfg

def generated_manifest(row, project, records, cfg, commit):
    modules = [{key: item[key] for key in ("path", "module", "bytes", "sha256", "git_blob")}
               for item in records if "module" in item]
    original = [item for item in records if "module" not in item]
    v.require(len(original) == 1, "Exactly one original literal target is required")
    segs = [x["module"] for x in modules if re.search(r"\.Segment[0-9]+$", x["module"])]
    indices = [int(x.rsplit("Segment", 1)[1]) for x in segs]
    v.require(indices == list(range(len(indices))) and indices, "Noncontiguous segment set")
    namespace = "E1052Session941d.Row" + str(row)
    targets = list(cfg["helper_axiom_targets"])
    targets += [namespace + ".initial", namespace + ".cutoff_exact"]
    targets += [namespace + ".segment" + str(i).zfill(2) for i in indices]
    targets += [namespace + "." + n for n in ("residual_closed", "position", "accepted", "closed")]
    targets += cfg["extra_axiom_targets"]
    manifest = {
        "schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
        "source_commit": commit,
        "scope": cfg["scope"],
        "original_source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
        "contract_module": cfg["contract_module"],
        "sources": modules,
        "inputs": [{key: original[0][key] for key in ("path", "bytes", "sha256", "git_blob")}],
        "axiom_targets": targets,
    }
    v.validate_manifest(manifest)
    v.check_sources(project, manifest)
    return manifest

def generate(args):
    row = args.row
    cfg = config(row)
    repo = args.repository.resolve()
    root = args.work.resolve()
    v.require(not root.exists(), "Generation directory must not exist")
    root.mkdir(parents=True)
    project = root / "project"
    project.mkdir()
    logs = root / "generation-evidence"
    logs.mkdir()
    tmp = root / "tmp"
    tmp.mkdir()
    runtime = args.toolchain.resolve()
    runtime_manifest = json.loads((runtime / "runtime-manifest.json").read_bytes())
    runtime_check = v.check_runtime(runtime, runtime_manifest)
    env = {"PATH": str(runtime / "bin") + ":/usr/bin:/bin",
           "LEAN_PATH": str(project), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
           "TMPDIR": str(tmp)}
    rec = v.Recorder(logs, project, env, 3500)
    result = {"schema_version": 1, "session_id": SESSION, "row": row,
              "status": "generation_pending", "started_utc": v.utc_now(),
              "generator_source_commit": cfg["source_commit"],
              "runtime": runtime_check, "proof_acceptance": False}
    records = []
    try:
        strict = [str(runtime / "bin/lean"), "--trust=0", "-j1",
                  "-DElab.async=false", "-DwarningAsError=true", "-M3500"]
        for spec in cfg["inputs"]:
            raw = pinned(repo, cfg["source_commit"], spec)
            put(project, spec["project_path"], raw)
            item = {"path": spec["project_path"], "repository_path": spec["repository_path"],
                    **v.binding(raw)}
            if spec.get("module"):
                item["module"] = spec["module"]
                command = rec.run("generation-compile-" + spec["module"],
                                  strict + ["-o", str(Path(spec["project_path"]).with_suffix(".olean")),
                                            spec["project_path"]], 300)
                v.require(not rec.text(command, "stdout") and not rec.text(command, "stderr"),
                          "Unexpected dependency compilation diagnostics")
            records.append(item)
        gen = pinned(repo, cfg["source_commit"], cfg["generator"])
        emitter = pinned(repo, cfg["source_commit"], cfg["emitter"])
        gen_name = "GenerateRow" + str(row) + ".lean"
        put(project, gen_name, gen)
        emitter_path = put(project, "emit_row.py", emitter)
        rec.run("generate-full-cursors", strict + ["--run", gen_name], 600)
        cursors = project / ("row" + str(row) + "-cursors.json")
        v.require(cursors.is_file() and cursors.stat().st_size > 0, "Missing full cursor data")
        destination = root / "generated"
        rec.run("emit-proof-candidates", [sys.executable, str(emitter_path),
                    "--cursors", str(cursors), cfg["emitter_output_option"], str(destination)], 120)
        if cfg.get("literal"):
            raw = pinned(repo, cfg["source_commit"], cfg["literal"])
            put(destination, cfg["literal"]["repository_path"], raw)
        row_prefix = "lemmas/E1052Session941d/Row" + str(row) + "/"
        paths = list((destination / row_prefix).glob("*.lean"))
        def order(path):
            stem = path.stem
            if stem == "Cursors": return (0, 0)
            if re.fullmatch(r"Segment[0-9]+", stem): return (1, int(stem[7:]))
            if stem == "Final": return (2, 0)
            if stem in ("Literal", "Contract"): return (3, 0)
            raise ValueError("Unexpected candidate module name")
        paths.sort(key=order)
        v.require(paths and paths[0].stem == "Cursors" and
                  sum(p.stem == "Final" for p in paths) == 1 and
                  paths[-1].stem in ("Literal", "Contract"), "Incomplete candidate closure")
        candidate_entries = []
        for path in paths:
            rel = path.relative_to(destination).as_posix()
            raw = path.read_bytes()
            item = {"path": rel, "repository_path": rel,
                    "module": rel[:-5].replace("/", "."), **v.binding(raw)}
            records.append(item)
            put(project, rel, raw)
            candidate_entries.append({"local_path": path.relative_to(root).as_posix(),
                "repository_path": rel, "bytes": len(raw), "sha256": v.digest(raw)})
        # Audit every candidate byte and import without reusing generation objects.
        preliminary = generated_manifest(row, project, records, cfg, None)
        manifest_path = root / "generated-source-records.json"
        write(manifest_path, {"schema_version": 1, "session_id": SESSION, "row": row,
                             "generator_source_commit": cfg["source_commit"], "records": records,
                             "source_commit": None, "status": "GENERATED_UNVERIFIED"})
        static = {
            "full-cursors.json": cursors.read_bytes(),
            "generated-source-records.json": manifest_path.read_bytes(),
            "generator.lean": gen, "emitter.py": emitter,
            "preliminary-source-manifest.json": (json.dumps(preliminary, indent=2, sort_keys=True) + "\n").encode(),
        }
        for name, raw in static.items():
            local = put(root, "publication/" + name, raw)
            candidate_entries.append({"local_path": local.relative_to(root).as_posix(),
                "repository_path": BASE + "/row" + str(row) + "/generated/" + name,
                "bytes": len(raw), "sha256": v.digest(raw)})
        write(root / "publish-candidate.json", {
            "schema_version": 1, "session_id": SESSION, "row": row,
            "kind": "candidate", "entries": candidate_entries})
        result.update(status="generated_unverified", source_modules=len(preliminary["sources"]),
                      segment_count=sum(".Segment" in x["module"] for x in preliminary["sources"]),
                      publication_manifest="publish-candidate.json", cursor_data=v.binding(cursors.read_bytes()))
    except Exception as exc:
        result.update(status="generation_failed", error=type(exc).__name__ + ": " + str(exc))
    finally:
        result["finished_utc"] = v.utc_now()
        write(logs / "result.json", result)
        v.write_evidence_index(logs)
    print(json.dumps(result, sort_keys=True))
    return 0 if result["status"] == "generated_unverified" else 1

def verify_published(args):
    row = args.row
    cfg = config(row)
    repo = args.repository.resolve()
    root = args.work.resolve()
    publication = json.loads(args.publication.read_bytes())
    commit = publication["source_commit"]
    v.require(re.fullmatch(r"[0-9a-f]{40}", commit), "Missing committed source checkpoint")
    subprocess.run(["git", "fetch", "--depth=1", "--no-tags", "--filter=blob:none",
                    "origin", commit], cwd=repo, check=True)
    records = json.loads((root / "generated-source-records.json").read_bytes())["records"]
    source_root = root / "frozen-project"
    source_root.mkdir()
    for item in records:
        raw = pinned(repo, commit, item)
        put(source_root, item["path"], raw)
    manifest = generated_manifest(row, source_root, records, cfg, commit)
    path = root / "frozen-source-manifest.json"
    write(path, manifest)
    origins = {"source_commit": commit, "generator_source_commit": cfg["source_commit"],
               "records": records, "source_snapshot": "Every byte reread with git show at the immutable published commit"}
    write(root / "source-origins.json", origins)
    runtime = args.toolchain.resolve()
    mp = runtime / "runtime-manifest.json"
    command = [sys.executable, str(HERE / "verify.py"),
               "--source-root", str(source_root), "--manifest", str(path),
               "--manifest-sha256", v.file_digest(path),
               "--toolchain", str(runtime), "--runtime-manifest", str(mp),
               "--runtime-manifest-sha256", v.file_digest(mp),
               "--output", str(args.output.resolve()), "--memory-mib", "3500",
               "--compile-seconds", "300", "--kernel-seconds", "300"]
    write(root / "verification-command.json", {"command": command, "source_commit": commit})
    return subprocess.run(command, check=False).returncode

def evidence(args):
    row = args.row
    root = args.work.resolve()
    result_path = args.output.resolve() / "result.json"
    v.require(result_path.is_file(), "No actual verification result to archive")
    result = json.loads(result_path.read_bytes())
    # Failed runs remain useful immutable evidence; never convert them to pass.
    run = os.environ.get("GITHUB_RUN_ID", "local")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "1")
    label = "run-" + run + "-attempt-" + attempt
    v.require(re.fullmatch(r"[A-Za-z0-9-]+", label), "Unsafe evidence identity")
    archive = root / (label + "-complete.tar.gz")
    v.require(not archive.exists(), "Evidence archive already exists")
    with tarfile.open(archive, "w:gz") as bundle:
        bundle.add(args.output.resolve(), arcname="verification", recursive=True)
        bundle.add(root / "generation-evidence", arcname="generation", recursive=True)
        for name in ("generated-source-records.json", "frozen-source-manifest.json",
                     "source-origins.json", "verification-command.json"):
            if (root / name).is_file():
                bundle.add(root / name, arcname=name)
    entries = []
    for path, name in [(archive, archive.name), (result_path, "result.json"),
                       (args.output.resolve() / "commands.json", "commands.json"),
                       (args.output.resolve() / "SHA256SUMS", "SHA256SUMS")]:
        if path.is_file():
            raw = path.read_bytes()
            local = root / ("evidence-export-" + name)
            local.write_bytes(raw)
            entries.append({"local_path": local.relative_to(root).as_posix(),
                "repository_path": BASE + "/row" + str(row) + "/receipts/" + label + "/" + name,
                "bytes": len(raw), "sha256": v.digest(raw)})
    # The exact five-field publisher ABI is distinct from the proof result.
    # Observed status and source commit remain in the exported result.json.
    write(root / "publish-evidence.json", {"schema_version": 1, "session_id": SESSION,
          "row": row, "kind": "evidence", "entries": entries})
    return 0

def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=("generate", "verify", "evidence"))
    p.add_argument("--row", type=int, choices=(685, 686, 687), required=True)
    p.add_argument("--repository", type=Path, required=True)
    p.add_argument("--toolchain", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--output", type=Path)
    p.add_argument("--publication", type=Path)
    args = p.parse_args()
    if args.mode != "generate" and args.output is None:
        p.error("--output is required for verification/evidence")
    if args.mode == "verify" and args.publication is None:
        p.error("--publication is required for verification")
    return {"generate": generate, "verify": verify_published, "evidence": evidence}[args.mode](args)

if __name__ == "__main__":
    sys.exit(main())
