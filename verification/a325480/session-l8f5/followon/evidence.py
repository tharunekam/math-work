"""Authenticate hosted proof artifacts and preserve their original receipts when reusing objects."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import zipfile

REPOSITORY = "tharunekam/math-work"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*\Z")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def api(path, cache):
    need(path.startswith("/repos/" + REPOSITORY + "/"), "API read outside the authorized proof repository")
    destination = cache / (hashlib.sha256(path.encode()).hexdigest() + ".json")
    if not destination.exists():
        cache.mkdir(parents=True, exist_ok=True)
        with destination.open("wb") as output:
            subprocess.run(["gh", "api", "--hostname", "github.com", path], stdout=output, check=True)
    return json.loads(destination.read_bytes())


def download(spec, work, require_completed_run=True):
    """Read one exact artifact, its workflow revision, and its actual source job."""
    work.mkdir(parents=True, exist_ok=True)
    cache = work / "api"
    need(spec["repository"] == REPOSITORY, "Wrong artifact repository")
    for key in ("run_id", "run_attempt", "artifact_id", "artifact_size"):
        need(isinstance(spec[key], int) and spec[key] > 0, "Unfilled artifact pin: " + key)
    for key, width in (("head_sha", 40), ("artifact_sha256", 64), ("workflow_sha256", 64), ("driver_sha256", 64), ("request_sha256", 64)):
        need(isinstance(spec[key], str) and re.fullmatch("[0-9a-f]{" + str(width) + "}", spec[key]), "Unfilled immutable pin: " + key)
    need(re.fullmatch(r"\.github/workflows/[A-Za-z0-9_.-]+\.ya?ml", spec["workflow_path"]), "Invalid workflow path")
    prefix = "/repos/" + REPOSITORY
    run_path = f"{prefix}/actions/runs/{spec['run_id']}/attempts/{spec['run_attempt']}"
    run = api(run_path, cache)
    need(run["head_sha"] == spec["head_sha"] and run["run_attempt"] == spec["run_attempt"], "Wrong source run revision/attempt")
    need(run["path"].split("@")[0] == spec["workflow_path"], "Wrong source workflow")
    if require_completed_run:
        need(run["status"] == "completed" and run["conclusion"] == "success", "Source workflow is not successfully complete")
    else:
        need(str(spec["run_id"]) == os.environ.get("GITHUB_RUN_ID") and spec["head_sha"] == os.environ.get("GITHUB_SHA"),
             "Only the current follow-on run can be read before full workflow completion")
    jobs = api(run_path + "/jobs?per_page=100", cache)["jobs"]
    matching = [j for j in jobs if j["name"] == spec["job_name"]]
    need(len(matching) == 1 and matching[0]["status"] == "completed" and matching[0]["conclusion"] == "success", "Exact source job has not succeeded")
    metadata = api(f"{prefix}/actions/artifacts/{spec['artifact_id']}", cache)
    need(metadata["name"] == spec["artifact_name"] and metadata["size_in_bytes"] == spec["artifact_size"], "Artifact identity or size differs")
    need(not metadata["expired"] and metadata["digest"] == "sha256:" + spec["artifact_sha256"], "Expired artifact or digest mismatch")
    need(metadata["workflow_run"]["id"] == spec["run_id"] and metadata["workflow_run"]["head_sha"] == spec["head_sha"], "Artifact belongs to a different run")
    workflow = api(f"{prefix}/contents/{spec['workflow_path']}?ref={spec['head_sha']}", cache)
    need(workflow.get("encoding") == "base64", "Workflow source is unavailable")
    workflow_bytes = base64.b64decode("".join(workflow["content"].split()), validate=True)
    need(hashlib.sha256(workflow_bytes).hexdigest() == spec["workflow_sha256"], "Source workflow code differs from the reviewed pin")
    (work / "source-workflow.yml").write_bytes(workflow_bytes)
    archive = work / "artifact.zip"
    with archive.open("wb") as output:
        subprocess.run(["gh", "api", "--hostname", "github.com", f"{prefix}/actions/artifacts/{spec['artifact_id']}/zip"], stdout=output, check=True)
    need(archive.stat().st_size == spec["artifact_size"] and sha(archive) == spec["artifact_sha256"], "Downloaded ZIP differs from its immutable pin")
    extraction = work / "extracted"
    extraction.mkdir()
    with zipfile.ZipFile(archive) as zipped:
        members = zipped.infolist()
        need(len(members) <= 20000, "Unexpected artifact member count")
        names = [m.filename for m in members]
        need(len(names) == len(set(names)), "Duplicate ZIP paths")
        for member in members:
            path = PurePosixPath(member.filename)
            need(not path.is_absolute() and ".." not in path.parts and "\\" not in member.filename, "Unsafe ZIP path")
            need(not stat.S_ISLNK(member.external_attr >> 16), "Artifact contains a symlink")
        bad = zipped.testzip()
        need(bad is None, "Artifact CRC failure: " + str(bad))
        zipped.extractall(extraction)
    write_json(work / "download.json", {"pins": spec, "run": run, "job": matching[0], "artifact": metadata,
                                        "archive_sha256": sha(archive), "workflow_sha256": spec["workflow_sha256"]})
    return extraction


def runtime(formal, request):
    """Match the fresh official runtime to the successful source run."""
    def git(repo):
        return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    formal = formal.resolve()
    need(git(formal) == request["revisions"]["formal"], "Wrong Formal Conjectures revision")
    package_lock = json.loads((formal / "lake-manifest.json").read_bytes())
    for package in package_lock["packages"]:
        need(git(formal / ".lake/packages" / package["name"]) == package["rev"], "Wrong runtime package revision")
    need(next(p["rev"] for p in package_lock["packages"] if p["name"] == "mathlib") == request["mathlib_commit"], "Wrong Mathlib pin")
    lean = shutil.which("lean")
    need(lean is not None, "Lean is unavailable")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    checker = prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    need("version 4.33.1," in version and request["lean_commit"] in version, "Wrong Lean compiler")
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
    paths = [(formal / p).resolve() for p in search.split(os.pathsep) if p] + [prefix / "lib/lean"]
    fingerprint = {"version": version, "compiler_sha256": sha(lean), "leanchecker_sha256": sha(checker),
                   "formal_commit": request["revisions"]["formal"], "lake_manifest_sha256": sha(formal / "lake-manifest.json"),
                   "mathlib_commit": request["mathlib_commit"]}
    return fingerprint, paths, str(lean), str(checker)


def sidecars(path):
    return {p.name: sha(p) for p in sorted(path.parent.glob(path.stem + ".olean*")) if p.is_file()}


def seed_manifest(seed, request, worker, seeds):
    if seed == 25:
        root = worker / request["seed25_prefix"]
        manifest_sha, archive_sha = request["seed25_manifest_sha256"], request["seed25_archive_sha256"]
    else:
        pins_file = seeds / request["nine_prefix"] / "nine-pins.json"
        need(sha(pins_file) == request["nine_pins_sha256"], "Nine-seed pin file differs")
        pins = next(p for p in json.loads(pins_file.read_bytes())["seeds"] if p["seed"] == seed)
        root = pins_file.parent / f"seed-{seed}"
        manifest_sha, archive_sha = pins["manifest_sha256"], pins["canonical_gzip_sha256"]
    description = root / f"adaptive-seed-{seed}.json"
    archive = root / f"adaptive-seed-{seed}.tar.gz"
    need(sha(description) == manifest_sha and sha(archive) == archive_sha, "Original seed input hashes differ")
    result = json.loads(description.read_bytes())
    need(result["seed"] == seed and result["archive_sha256"] == archive_sha, "Seed manifest disagrees with archive pin")
    return result


def audit_source(seed, manifest):
    groups = manifest["groups"]
    lines = ["import " + g["result"] for g in groups] + [f"import Owner36AdaptiveSeed{seed}"]
    claims = []
    for group in groups:
        data = group["data"].removesuffix("Data") + ".Owner36FullChecks"
        claims += [(data + ".allAuthentic", "Owner36Mask.Authentic " + data + ".packedOracle"),
                   (f"A325480Modular.AnchorCertificate.adaptive_{seed}_span_{group['lo']}_{group['hi']}",
                    f"A325480Modular.AnchorCertificate.Covered {seed} {group['lo']} {group['hi']}")]
    claims.append((f"A325480Modular.AnchorCertificate.checkedAdaptiveSeed{seed}", f"A325480Modular.checkOwnerSeed 36 {seed} = true"))
    lines += ["", "/-! Exact registered types and recursive axiom reports for the selected original adaptive results. -/", "",
              "open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2", ""]
    for claim, typ in claims:
        lines += [f"example : {typ} := {claim}", "#check " + claim, "#print axioms " + claim]
    return ("\n".join(lines) + "\n").encode(), claims


def authenticate(extraction, spec, request, seed, manifest, current_runtime, external_paths):
    """Check every source, object, import, original command/log, exact type, and axiom report."""
    candidates = []
    for path in extraction.rglob("summary.json"):
        value = json.loads(path.read_bytes())
        if value.get("seed") == seed and value.get("complete") is True and value.get("all_groups") is True:
            candidates.append((path, value))
    need(len(candidates) == 1, "Expected exactly one complete full-seed summary")
    summary_path, summary = candidates[0]
    result, build, raw = summary_path.parent, summary_path.parent / "build", summary_path.parent / "raw"
    need(summary["session"] == request["session"] and summary["official_checked"] is False, "Wrong source scope/session")
    need(summary["driver_checkout_commit"] == summary["github_sha"] == spec["head_sha"], "Source checkout is not bound to the source run")
    need(int(summary["github_run_id"]) == spec["run_id"] and int(summary["github_run_attempt"]) == spec["run_attempt"], "Source receipt run identity differs")
    need(summary["driver_sha256"] == spec["driver_sha256"] and summary["request_sha256"] == spec["request_sha256"], "Source driver/request differs")
    for name, wanted in (("replay.py", spec["driver_sha256"]), ("request.json", spec["request_sha256"])):
        need(any(sha(p) == wanted for p in extraction.rglob(name) if p.is_file()), "Artifact omits its reviewed " + name)
    need(summary["source_revisions"] == request["revisions"] and summary["runtime"] == current_runtime, "Source inputs or runtime differ")
    groups = manifest["groups"]
    need(summary["groups"] == list(range(len(groups))) and summary["offsets"] == 71
         and summary["tree_nodes"] == manifest["nodes"] and summary["assembly_checked"] is True, "Incomplete seed coverage")
    generated, claims = audit_source(seed, manifest)
    canonical = {r["module"] for r in request["dependencies"] if r.get("canonical")}
    expected = {r["module"]: r["sha256"] for r in request["dependencies"]}
    expected.update(manifest["modules"])
    audit_module = f"AdaptiveResultAudit{seed}"
    expected[audit_module] = hashlib.sha256(generated).hexdigest()
    need(set(summary["records"]) == set(expected), "Incomplete or unexpected native module receipts")
    need((build / (audit_module + ".lean")).read_bytes() == generated, "Generated exact-type audit source differs")
    inventory = {}
    for module, source_sha in expected.items():
        need(NAME.fullmatch(module), "Unsafe source module")
        source = build / (module.replace(".", "/") + ".lean")
        obj = source.with_suffix(".olean")
        need(sha(source) == source_sha, "Source bytes differ: " + module)
        row = json.loads((raw / (module + ".json")).read_bytes())
        need(row == summary["records"][module] and row["complete"] is True and row["module"] == module
             and row["source_sha256"] == source_sha and row["runtime"] == current_runtime
             and row["canonical_ancestor"] == (module in canonical), "Native receipt identity differs: " + module)
        with obj.open("rb") as stream:
            need(stream.read(5) == b"olean", "Invalid native object")
        need(row["objects"] == sidecars(obj), "Object companion hashes differ: " + module)
        imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.read_text(), re.M)
        need(set(row["direct_imports"]) == set(imports), "Import inventory differs: " + module)
        for dep in imports:
            path = Path(dep.replace(".", "/") + ".olean")
            locations = ([build] if dep in expected else []) + external_paths
            imported = next((p / path for p in locations if (p / path).is_file()), None)
            need(imported is not None, "Missing genuine import object: " + dep)
            need(row["direct_imports"][dep] == {"olean_sha256": sha(imported), "sidecars": sidecars(imported)}, "Imported objects differ: " + dep)
        compiler_args = ["--root=.", "-j1", "-M12000", "-DElab.async=false",
                         *([] if module in canonical else ["-DwarningAsError=true"]),
                         "-o", str(obj.relative_to(build)), str(source.relative_to(build))]
        expected_stages = [("compiler", "lean", compiler_args)]
        if module not in canonical:
            expected_stages.append(("kernel", "leanchecker", ["-v", module]))
        need(len(row["stages"]) == len(expected_stages), "Missing compiler or independent kernel replay")
        for stage, (label, executable, arguments) in zip(row["stages"], expected_stages):
            need(stage["stage"] == label and stage["exit_code"] == 0 and Path(stage["argv"][0]).name == executable
                 and stage["argv"][1:] == arguments, "Unexpected original command or exit: " + module)
            log = raw / (module + "." + label + ".log")
            need(stage["combined_output"] == log.name and stage["combined_output_sha256"] == sha(log), "Raw compiler/kernel log differs")
            text = log.read_text(errors="replace")
            need(module in canonical or "sorryAx" not in text, "New source reports sorryAx")
            if label == "kernel":
                need(text.strip() == "replaying " + module, "Unexpected independent kernel output")
        inventory[module] = {"source_sha256": source_sha, "objects": row["objects"], "receipt_sha256": sha(raw / (module + ".json"))}
    audit_log = (raw / (audit_module + ".compiler.log")).read_text()
    reports = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit_log)
    need([name for name, _ in reports] == [name for name, _ in claims], "Raw recursive axiom report has wrong declarations")
    expected_claims = [{"declaration": name, "expected_type": typ,
                        "axioms": [a.strip() for a in reports[i][1].split(",") if a.strip()]} for i, (name, typ) in enumerate(claims)]
    need(summary["claims"] == expected_claims and all(set(c["axioms"]) <= ALLOWED for c in expected_claims), "Final exact-type/axiom closure differs")
    return result, {"complete": True, "seed": seed, "origin": spec, "summary_sha256": sha(summary_path),
                    "module_inventory": inventory, "claims": expected_claims, "offsets": 71, "tree_nodes": manifest["nodes"]}


def copy_modules(result, output, modules):
    """Never edit original receipts or synthesize new compiler output."""
    build, raw = output / "build", output / "raw"
    build.mkdir(parents=True, exist_ok=True)
    raw.mkdir(exist_ok=True)
    for module in modules:
        source = result / "build" / (module.replace(".", "/") + ".lean")
        targets = [source, *source.parent.glob(source.stem + ".olean*")]
        for path in targets:
            dest = build / path.relative_to(result / "build")
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                need(sha(dest) == sha(path), "Conflicting authenticated object/source: " + str(dest))
            else:
                shutil.copyfile(path, dest)
        for path in (result / "raw").glob(module + ".*"):
            dest = raw / path.name
            if dest.exists():
                need(sha(dest) == sha(path), "Conflicting authenticated raw receipt: " + path.name)
            else:
                shutil.copyfile(path, dest)
