"""Authenticate fixed row725 evidence and create unattached owned Git objects. Never runs Lean."""
import argparse
import base64
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

sys.dont_write_bytecode = True
HEAD = "ced62e9cc1450fbcc9046f7bb66499bd8dcfc151"
RUN, JOB, WORKFLOW_ID = 49252266384, 151525039168, 453266008
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
BASE = "verification/erdos1052/session-5a57/row725"
AUTH_WORKFLOW = ".github/workflows/e1052-row725-artifact-auth-5a57.yml"
READER_FREEZE = "7103621562b4884684f00891312fe7025918d359"
READER_PATH = "verification/e107-reduced-9538/session-5a57/source-clean/audit_artifact.py"
READER_SHA256 = "615cc1234b242a26767e1425bed0bcaf08c62276264f1e39e8357782a0ccc602"
REQUEST_BLOB = "9b021a6b158dc3187318694a4fa081d56478dd14"
VERIFIER_BLOB = "d45e6d12a46359f5c934a6c451cfc023a12cd1a2"
API = "https://api.github.com/repos/tharunekam/math-work"
CASES = {
    "complete": {
        "id": 16733842471,
        "size": 7778296,
        "sha256": "583cf2abe7bbb10648a706121accb29ab6d9782f7c05a54e2453c52bacc949ae"
    },
    "prepared": {
        "id": 16734731231,
        "size": 3572954,
        "sha256": "8954ea07c645f13d37fb6658b49bd2f1c56f1067dc32e47d9bf3f5bfe81fbdbf"
    }
}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def fp(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf-8")

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args]).decode().strip()

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, file, code, message, headers, url):
        return None

FROZEN_GENERATION = {"cursors_sha256":"d07d334200b0a94cbcac6187696083a569c4d088cf08efe09022f6981cc5612f","generated_manifest_sha256":"cacdf8af2ec400a168a25d6e8989e05d9493fc317f9602bc251433d650fac49d","segments":28}
SOURCE_MANIFEST_SHA256 = "c28dc9b08eb5e4d9ac55dae4c8780aa4256f70792e9287925f1ee21004a7aaf7"
PACKED = 0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37

def authenticate_generation(complete, manifest, pre, post, rows):
    cursor_raw = complete.read("prepared/source/row725-cursors.json")
    generated_raw = complete.read("prepared/source/row725-generated-manifest.json")
    need(sha(cursor_raw) == FROZEN_GENERATION["cursors_sha256"]
         and sha(generated_raw) == FROZEN_GENERATION["generated_manifest_sha256"],
         "Observed generation bytes differ")
    need(manifest["generation"] == pre["generation"] == post["generation"] == FROZEN_GENERATION,
         "Frozen generation bindings differ")
    cursor, generated = json.loads(cursor_raw), json.loads(generated_raw)
    need(pre["segments"] == post["segments"] == generated["segments"] == 28
         and len(cursor["cursors"]) == 29, "Observed segment/cursor count differs")
    need((cursor["row"], cursor["w"], cursor["e"], cursor["mode"], cursor["position"],
          cursor["packed"], cursor["cutoff"], cursor["encoded_digits"], cursor["chunk_fuel"])
         == (725, 2957, 53, "sixHoles", 3, PACKED, 36028797018963968, 874, 32),
         "Original cursor metadata differs")
    word, digits = PACKED >> 7, []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    code = sum(value * 9**index for index, value in enumerate(digits))
    need(len(digits) == 874 and cursor["cursors"][0] ==
         [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]
         and cursor["cursors"][-1] == [[], 0], "Original initial/complete terminal cursor differs")
    for index, current in enumerate(cursor["cursors"]):
        need(current[1] == code // (9 ** min(32 * index, 874))
             and (index == 28 or len(current[0]) > 0), "Cursor code suffix/complete frontier differs")
    need(generated["files"] == [{"path": row["path"], "sha256": row["sha256"]} for row in rows[3:-1]]
         and generated["encoded_digits"] == 874 and generated["segment_fuel"] == 32
         and generated["original_manifest_index"] == 725 and generated["original_position"] == 3
         and generated["pending_counts"] == [len(current[0]) for current in cursor["cursors"]],
         "Generated source or cursor inventory differs")
    need(pre["source_modules"] == post["source_modules"] == len(rows) == 34
         and pre["commands_expected"] == post["commands_passed"] == 71
         and pre["axiom_reports_expected"] == post["axiom_reports"] == 51,
         "Actual frozen source/command/report counts differ")
    return FROZEN_GENERATION.copy()

def main():
    cli = argparse.ArgumentParser()
    for name in ("frozen", "archive-reader", "output"):
        cli.add_argument("--" + name, required=True, type=Path)
    args = cli.parse_args()
    frozen, reader_root, output = args.frozen.resolve(), args.archive_reader.resolve(), args.output.resolve()
    need(not output.exists(), "Authentication output must be fresh")
    output.mkdir(parents=True)
    result = {"schema": "e1052-row725-artifact-auth-v1", "session": "sess-20261214-0558-5a57",
              "original_head": HEAD, "original_run": RUN, "original_attempt": 1,
              "original_job": JOB, "workflow_id": WORKFLOW_ID,
              "evidence_authenticated": False, "accepted_native_row": False,
              "official_stock_accepted": False, "root_problem_proved": False,
              "publication_performed": False, "lean_executed": False,
              "authentication_head": os.environ.get("GITHUB_SHA"),
              "authentication_run": os.environ.get("GITHUB_RUN_ID"), "failure": None}
    archives = {}
    token = os.environ.get("GH_TOKEN")
    headers = {"Authorization": "Bearer " + (token or ""), "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "row725-fixed-artifact-authenticator"}
    opener = urllib.request.build_opener(NoRedirect())

    def download(url, limit):
        need(url.startswith(API + "/"), "Unexpected authenticated API origin")
        try:
            response = opener.open(urllib.request.Request(url, headers=headers), timeout=60)
        except urllib.error.HTTPError as error:
            need(error.code in (302, 303), "API download failed")
            target = error.headers["Location"]
            error.close()
            parsed = urllib.parse.urlsplit(target)
            need(parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password,
                 "Unsafe download redirect")
            response = urllib.request.urlopen(urllib.request.Request(
                target, headers={"User-Agent": headers["User-Agent"]}), timeout=60)
        with response:
            raw = response.read(limit + 1)
        need(len(raw) <= limit, "Oversized authenticated response")
        return raw

    def api_json(path, name):
        raw = download(API + path, 4 * 1024**2)
        (output / name).write_bytes(raw)
        return json.loads(raw)

    def post_git(path, payload):
        need(path in ("/git/blobs", "/git/trees"), "Git mutation is outside unattached objects")
        req = urllib.request.Request(API + path,
            data=json.dumps(payload).encode(), headers={**headers, "Content-Type": "application/json"}, method="POST")
        with opener.open(req, timeout=60) as response:
            raw = response.read(4 * 1024**2 + 1)
        need(len(raw) <= 4 * 1024**2, "Oversized Git object response")
        return json.loads(raw)

    def nested_index(archive, prefix):
        name, listed = prefix + "/SHA256SUMS", {}
        for line in archive.read(name).decode().splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            need(match is not None, "Malformed nested checksum")
            rel = match[2]
            library.safe_name(rel)
            need(rel not in listed and rel != "SHA256SUMS", "Duplicate nested checksum")
            listed[rel] = match[1]
        actual = {n[len(prefix) + 1:] for n in archive.files if n.startswith(prefix + "/") and n != name}
        need(set(listed) == actual, "Nested checksum inventory differs")
        for rel, digest in listed.items():
            need(archive.hashes[prefix + "/" + rel]["sha256"] == digest, "Nested checksum differs")

    try:
        need(token, "Missing GitHub token for read and unattached-object export")
        own = Path(git(Path(__file__).resolve().parent, "rev-parse", "--show-toplevel"))
        need(git(own, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "Wrong executing auth controls")
        for path in (Path(__file__).resolve(), own / AUTH_WORKFLOW):
            rel, raw = path.relative_to(own).as_posix(), path.read_bytes()
            need(subprocess.check_output(["git", "-C", str(own), "show", "HEAD:" + rel]) == raw,
                 "Uncommitted authentication control")
            target = output / "authentication-controls" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
        need(git(frozen, "rev-parse", "HEAD") == HEAD, "Wrong frozen proof controls")
        need(git(reader_root, "rev-parse", "HEAD") == READER_FREEZE, "Wrong frozen archive reader")
        reader_path, verifier_path = reader_root / READER_PATH, frozen / BASE / "verify.py"
        need(sha(reader_path.read_bytes()) == READER_SHA256, "Frozen archive reader changed")
        need(fp(verifier_path.read_bytes())["git_blob"] == VERIFIER_BLOB, "Frozen verifier changed")
        request_raw = (frozen / BASE / "request.json").read_bytes()
        need(fp(request_raw)["git_blob"] == REQUEST_BLOB, "Frozen active request changed")
        request = json.loads(request_raw)
        need(request["enabled"] is True, "Frozen request was not active")
        library, checker = load_module("pinned_zip_reader", reader_path), load_module("pinned_verifier", verifier_path)
        run = api_json(f"/actions/runs/{RUN}", "run-final.json")
        jobs = api_json(f"/actions/runs/{RUN}/attempts/1/jobs?per_page=100", "jobs-final.json")
        need(run["id"] == RUN and run["run_attempt"] == 1 and run["head_sha"] == HEAD
             and run["head_branch"] == BRANCH and run["event"] == "push" and run["workflow_id"] == WORKFLOW_ID
             and run["repository"]["full_name"] == run["head_repository"]["full_name"] == "tharunekam/math-work"
             and run["status"] == "completed" and run["conclusion"] == "success", "Original run did not succeed")
        need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Unexpected job inventory")
        job = jobs["jobs"][0]
        need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == 1
             and job["head_sha"] == HEAD and job["head_branch"] == BRANCH
             and job["status"] == "completed" and job["conclusion"] == "success", "Original job did not succeed")
        for name in ("Generate and freeze exact full-cursor obligations",
                     "Fresh strict compilation and independent kernel replay of the frozen complete graph"):
            matches = [step for step in job["steps"] if step["name"] == name]
            need(len(matches) == 1 and matches[0]["conclusion"] == "success", "Required original stage failed")
        log = download(f"{API}/actions/jobs/{JOB}/logs", 4 * 1024**2)
        (output / "original-job.log").write_bytes(log)
        for kind, case in CASES.items():
            artifact = api_json(f'/actions/artifacts/{case["id"]}', kind + "-artifact.json")
            need(artifact["id"] == case["id"] and not artifact["expired"]
                 and artifact["size_in_bytes"] == case["size"] and artifact["digest"] == "sha256:" + case["sha256"]
                 and artifact["name"] == f"e1052-row725-{kind}-5a57-{RUN}-1", "Wrong fixed artifact")
            origin = artifact["workflow_run"]
            need(origin["id"] == RUN and origin["head_sha"] == HEAD and origin["head_branch"] == BRANCH
                 and origin["repository_id"] == run["repository"]["id"]
                 and origin["head_repository_id"] == run["head_repository"]["id"], "Artifact origin mismatch")
            raw = download(f'{API}/actions/artifacts/{case["id"]}/zip', case["size"])
            need(len(raw) == case["size"] and sha(raw) == case["sha256"], "Original ZIP byte mismatch")
            path = output / (kind + "-original.zip")
            path.write_bytes(raw)
            archives[kind] = library.Archive(path, artifact)
        prepared, complete = archives["prepared"], archives["complete"]
        for name in prepared.files:
            if name != "SHA256SUMS":
                need(name in complete.files and prepared.hashes[name] == complete.hashes[name],
                     "Prepared snapshot changed before final archive: " + name)
        nested_index(prepared, "prepared")
        nested_index(complete, "prepared")
        nested_index(complete, "proof")
        pre, post = complete.data("prepare-result.json"), complete.data("prove-result.json")
        manifest = complete.data("prepared/source-manifest.json")
        proof = complete.data("proof/result.json")
        need(complete.read("proof/verify.py") == verifier_path.read_bytes()
             and proof["runner_sha256"] == sha(verifier_path.read_bytes()), "Archived canonical verifier differs")
        need(pre["status"] == "prepared" and pre["native_row_proved"] is False
             and post["status"] == "proved" and post["native_row_proved"] is True, "Producer stage verdict differs")
        for stage in (pre, post):
            need(stage["head"] == HEAD and stage["run_id"] == str(RUN) and stage["run_attempt"] == "1",
                 "Stage identity differs")
            need(all(stage[key] is False for key in ("official_stock_accepted", "root_problem_proved",
                 "publication_performed")), "Producer overclaims scope")
        for rel, expected in {**request["control_blobs"], BASE + "/request.json": REQUEST_BLOB}.items():
            raw = (frozen / rel).read_bytes()
            need(fp(raw)["git_blob"] == expected and complete.read("provenance/" + rel) == raw,
                 "Original executing control differs")
            need(pre["controls"][rel] == post["controls"][rel] == fp(raw), "Control receipt differs")
        source_sha = sha(complete.read("prepared/source-manifest.json"))
        need(source_sha == SOURCE_MANIFEST_SHA256 == pre["source_manifest_sha256"] == proof["source_manifest_sha256"]
             and complete.read("prepared/source-manifest.json") == complete.read("proof/source-manifest.json"),
             "Source manifest bindings differ")
        names = ["PureNumericDefault", "lemmas.H3ResidualF2f3.Composition", "lemmas.H3SegmentedF2f3.Adapter"]
        prefix = "lemmas.E1052Session5a57.Row725."
        names += [prefix + n for n in ["Cursors"] + [f"Segment{i:02d}" for i in range(28)] + ["Final"]]
        names += ["review.Row725Contract"]
        rows = manifest["sources"]
        need([r["module"] for r in rows] == names and len(rows) == 34, "Exact source inventory differs")
        generation_binding = authenticate_generation(complete, manifest, pre, post, rows)
        need(manifest["contract_module"] == "review.Row725Contract" and manifest["source_commit"] is None
             and manifest["generated_by_control_commit"] == HEAD
             and manifest["claim_commit"] == request["source_commit"]
             and manifest["original_source_commit"] == request["original_source_commit"], "Source provenance differs")
        need(len(manifest["inputs"]) == 1, "Unexpected nonmodule input")
        expected_sources, available = [], set()
        for row in rows + manifest["inputs"]:
            rel = row["path"]
            raw = complete.read("prepared/source/" + rel)
            need(fp(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
                 and complete.read("proof/project/" + rel) == raw, "Source bytes differ: " + rel)
            entry = {"path": rel, **fp(raw)}
            if "module" in row:
                entry["source_audit"] = checker.source_audit(raw, row["module"], available)
                available.add(row["module"])
            expected_sources.append(entry)
        for label in ("sources_before", "sources_after", "snapshot_sources_after"):
            need(proof[label] == expected_sources, "Source audit receipt differs: " + label)
        for item in request["inputs"]:
            match = next((r for r in rows + manifest["inputs"] if r["path"] == item["path"]), None)
            need(match and all(match[k] == item[k] for k in ("bytes", "sha256", "git_blob")), "Original input pin differs")
        need(rows[-1]["git_blob"] == "edb1357be4325c39713029be57e011f77a36501c", "Literal contract changed")
        helper = [
            "H3ResidualF2f3.residual_singleton", "H3ResidualF2f3.child_splice", "H3ResidualF2f3.decode_succ",
            "H3ResidualF2f3.advance_preserves_residual", "H3ResidualF2f3.compose_segments",
            "H3ResidualF2f3.decode_of_advance", "H3ResidualF2f3.decode_of_segment_and_residual",
            "H3ResidualF2f3.run_of_residual", "H3ResidualF2f3.run_of_advance",
            "H3ResidualF2f3.test_of_residual", "H3ResidualF2f3.test_of_advance",
            "H3SegmentedF2f3.cachedAdvance_eq", "H3SegmentedF2f3.checkSegment_sound",
            "H3SegmentedF2f3.checkSegment_preserves_residual"]
        targets = helper + ["E1052Session5a57.Row725." + n for n in
            ["initial", "cutoff_exact"] + [f"segment{i:02d}" for i in range(28)]
            + ["residual_closed", "position", "accepted", "closed"]]
        targets += ["Row725Contract." + n for n in ("position", "accepted", "closed")]
        need(manifest["axiom_targets"] == targets and len(targets) == 51, "Axiom inventory differs")
        runtime_raw = complete.read("setup/runtime-manifest.json")
        runtime, runtime_sha = json.loads(runtime_raw), sha(runtime_raw)
        for name in ("prepared/runtime-manifest.json", "proof/runtime-manifest.json"):
            need(complete.read(name) == runtime_raw, "Runtime manifest copies differ")
        need(runtime_sha == pre["runtime_manifest_sha256"] == post["runtime_manifest_sha256"]
             == proof["runtime_manifest_sha256"], "Runtime manifest hash differs")
        setup = complete.data("setup/runtime-install.json")
        need(setup["status"] == "passed" and setup["archive_authenticated"] is True
             and setup["archive_sha256"] == checker.RELEASE_SHA256
             and setup["archive_bytes"] == 570405234
             and setup["runtime_manifest_sha256"] == runtime_sha, "Original SDK setup failed")
        need(runtime["toolchain"] == checker.TOOLCHAIN and runtime["compiler_commit"] == checker.COMPILER_COMMIT
             and runtime["release_sha256"] == checker.RELEASE_SHA256
             and runtime["release_url"] == checker.RELEASE_URL, "Runtime identities differ")
        runtime_files = {item["path"]: item for item in runtime["files"]}
        need(len(runtime_files) == len(runtime["files"]) == setup["runtime_files_and_symlinks"],
             "Runtime inventory differs")
        for path, expected in checker.BINARY_SHA256.items():
            need(runtime_files[path]["sha256"] == expected, "Compiler/checker runtime binding differs")
        for stage in (pre, post, proof):
            for key in ("runtime", "runtime_before", "runtime_after"):
                if key in stage:
                    check = stage[key]
                    need(check["status"] == "passed" and check["compiler_commit"] == checker.COMPILER_COMMIT
                         and check["release_sha256"] == checker.RELEASE_SHA256
                         and check["files_and_symlinks"] == len(runtime_files)
                         and check["binary_sha256"] == checker.BINARY_SHA256, "Producer runtime check differs")
        result["runtime_assurance"] = "SDK bytes are not embedded in these ZIPs; exact archive/binary/manifests and successful before/after runtime checks are attested by the authenticated pinned producer."
        commands = complete.data("proof/commands.json")
        need(proof["status"] == "passed" and proof["commands_total"] == proof["commands_passed"] == 71
             and len(commands) == 71 and proof["stock_checker_verdict"] is None
             and proof["upstream_publication"] is None, "Canonical proof receipt differs")
        sdk, project = proof["toolchain_root"], commands[0]["cwd"]
        need(project.endswith("/proof/project"), "Unexpected fresh proof root")
        environment = {"PATH": sdk + "/bin:/usr/bin:/bin", "LEAN_PATH": project,
                       "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": project.removesuffix("/project") + "/tmp",
                       "LEAN_NUM_THREADS": "1", "MALLOC_ARENA_MAX": "1"}
        strict = [sdk + "/bin/lean", "--trust=0", "-j1", "-DElab.async=false",
                  "-DwarningAsError=true", "-M3500"]
        expected_commands = [("compiler-version", [sdk + "/bin/lean", "--version"], 30)]
        for row in rows:
            expected_commands += [("compile-" + row["module"], strict + ["-o",
                str(Path(row["path"]).with_suffix(".olean")), row["path"]], 300),
                ("kernel-" + row["module"], [sdk + "/bin/leanchecker", "--verbose", row["module"]], 300)]
        expected_commands += [("compile-axiom-audit", strict +
            ["-o", "VerificationAxiomAudit.olean", "VerificationAxiomAudit.lean"], 300),
            ("kernel-axiom-audit", [sdk + "/bin/leanchecker", "--verbose", "VerificationAxiomAudit"], 300)]
        peak, elapsed = 0, 0.0
        audit_stdout = None
        for i, (command, expected) in enumerate(zip(commands, expected_commands)):
            label, argv, timeout = expected
            need(command["index"] == i and command["label"] == label and command["argv"] == argv
                 and command["cwd"] == project and command["environment"] == environment
                 and command["status"] == "passed" and command["exit_code"] == 0
                 and command["failure_reason"] is None and command["timeout_seconds"] == timeout
                 and command["rss_limit_mib"] == 3500 and command["rss_sampling_seconds"] == 0.2,
                 "Canonical command contract differs: " + label)
            streams = {}
            for kind in ("stdout", "stderr", "resources"):
                item = command[kind]
                rel = "proof/" + item["path"]
                need(complete.hashes[rel]["bytes"] == item["bytes"]
                     and complete.hashes[rel]["sha256"] == item["sha256"], "Command stream hash differs")
                streams[kind] = complete.read(rel)
            need(not streams["stderr"], "Canonical command emitted stderr")
            samples = [json.loads(line) for line in streams["resources"].splitlines()]
            need(samples and max(s["rss_bytes"] for s in samples) == command["peak_sampled_group_rss_bytes"]
                 and command["peak_sampled_group_rss_bytes"] <= 3500 * 1024**2
                 and command["elapsed_seconds"] <= timeout + 1, "Resource receipt differs")
            peak = max(peak, command["peak_sampled_group_rss_bytes"])
            elapsed = max(elapsed, command["elapsed_seconds"])
            if label == "compiler-version":
                version = streams["stdout"].decode().strip()
                need(version == proof["compiler_version"] and "version 4.33.1," in version
                     and checker.COMPILER_COMMIT in version, "Compiler version differs")
            elif label == "compile-axiom-audit":
                audit_stdout = streams["stdout"].decode()
            elif label.startswith("compile-"):
                need(not streams["stdout"], "Ordinary source emitted diagnostics")
            else:
                module = "VerificationAxiomAudit" if label == "kernel-axiom-audit" else label[len("kernel-"):]
                need(("replaying " + module) in streams["stdout"].decode(), "Missing independent kernel replay")
        reports = checker.parse_axioms(audit_stdout, targets)
        need(reports == proof["axiom_reports"], "Raw recursive axiom reports differ")
        generated_audit = "".join("import " + row["module"] + "\n" for row in rows)
        generated_audit += "\n" + "".join("#print axioms " + n + "\n" for n in targets)
        need(complete.read("proof/project/VerificationAxiomAudit.lean") == generated_audit.encode(),
             "Generated named audit source differs")
        native_suffixes = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir")
        actual_objects = {n[len("proof/project/"):]: {"path": n[len("proof/project/"):],
            "bytes": h["bytes"], "sha256": h["sha256"]} for n, h in complete.hashes.items()
            if n.startswith("proof/project/") and n.endswith(native_suffixes)}
        need(actual_objects == {x["path"]: x for x in proof["objects"]}, "Native object inventory differs")
        allowed_objects = {name.replace(".", "/") + suffix
                           for name in names + ["VerificationAxiomAudit"] for suffix in native_suffixes}
        need(set(actual_objects).issubset(allowed_objects), "Unexpected candidate object")
        for name in names + ["VerificationAxiomAudit"]:
            complete.family("proof/project/" + name.replace(".", "/") + ".lean")
        lean_files = {n[len("proof/project/"):] for n in complete.files
                      if n.startswith("proof/project/") and n.endswith(".lean")}
        need(lean_files == {r["path"] for r in rows + manifest["inputs"]} | {"VerificationAxiomAudit.lean"},
             "Unexpected fresh source file")
        generation = complete.data("generation/commands.json")
        need(generation == pre["generation_commands"] and len(generation) == 5
             and all(x["status"] == "passed" and x["exit_code"] == 0 for x in generation),
             "Preparatory command inventory differs")
        for command in generation:
            for kind in ("stdout", "stderr", "resources"):
                item = command[kind]
                actual = complete.hashes["generation/" + item["path"]]
                need(actual["sha256"] == item["sha256"] and actual["bytes"] == item["bytes"],
                     "Preparatory stream binding differs")
        observed = [(int(i), name) for i, name in
                    re.findall(r"(?m)^\S+ \[(\d{3})\] ([^\r\n]+)\r?$", log.decode("utf-8-sig"))]
        need(observed == [(x["index"], x["label"]) for x in generation + commands],
             "Authenticated original job log disagrees with native command order")
        need(post["canonical_entrypoint"]["kind"] == "in-process Python call"
             and post["canonical_entrypoint"]["function"] == "main"
             and post["canonical_entrypoint"]["file"].endswith("/driver/" + BASE + "/verify.py"),
             "Canonical invocation semantics differ")
        entrypoint = post["canonical_entrypoint"]
        result_root = project.removesuffix("/proof/project")
        need(proof["source_root"] == result_root + "/prepared/source", "Original source root differs")
        expected_call = [entrypoint["file"], "--source-root", proof["source_root"],
            "--manifest", result_root + "/prepared/source-manifest.json",
            "--manifest-sha256", source_sha, "--toolchain", sdk,
            "--runtime-manifest", sdk + "/runtime-manifest.json",
            "--runtime-manifest-sha256", runtime_sha, "--output", result_root + "/proof",
            "--memory-mib", "3500", "--compile-seconds", "300", "--kernel-seconds", "300"]
        need(entrypoint["sys_argv"] == expected_call
             and proof["memory_mib"] == 3500 and proof["compile_seconds"] == proof["kernel_seconds"] == 300,
             "Canonical in-process argv or limits differ")
        need(post["proof_receipt"] == fp(complete.read("proof/result.json")), "Final proof receipt hash differs")
        result.update(evidence_authenticated=True, accepted_native_row=True, source_modules=34,
                      native_commands=71, axiom_reports=51, preparatory_commands=5,
                      peak_sampled_group_rss_bytes=peak, longest_native_command_seconds=elapsed,
                      source_manifest_sha256=source_sha, runtime_manifest_sha256=runtime_sha,
                      generation=generation_binding, segments=28,
                      archives={kind: value.identity for kind, value in archives.items()},
                      original_job_log=fp(log), object_parts=len(actual_objects))
        # Export only authenticated owned mathematical files and compact evidence.
        entries, exported, blob_cache = [], [], {}
        def export(path, raw):
            library.safe_name(path)
            need(path.startswith("lemmas/E1052Session5a57/Row725/")
                 or path.startswith(BASE + "/result/"), "Export leaves the authorized owned prefixes")
            identity = fp(raw)
            blob = identity["git_blob"]
            if blob not in blob_cache:
                made = post_git("/git/blobs", {"encoding": "base64",
                                              "content": base64.b64encode(raw).decode()})
                need(made["sha"] == blob, "Git blob readback identity differs")
                blob_cache[blob] = True
            entries.append({"path": path, "mode": "100644", "type": "blob", "sha": blob})
            exported.append({"path": path, **identity})
        for row in rows:
            if row["path"].startswith("lemmas/E1052Session5a57/Row725/"):
                export(row["path"], complete.read("proof/project/" + row["path"]))
        need(len(entries) == 30, "Unexpected owned mathematical file count")
        records = []
        for name in sorted(complete.files):
            if name.endswith(native_suffixes):
                continue
            raw = complete.read(name)
            records.append({"path": name, **complete.hashes[name],
                            "base64": base64.b64encode(raw).decode()})
        bundle = {"schema": "row725-complete-original-text-bundle-v1",
                  "archive_identity": complete.identity, "files": records,
                  "all_original_file_identities": complete.hashes,
                  "prepared_original_checksum_file_base64":
                      base64.b64encode(prepared.read("SHA256SUMS")).decode()}
        bundle_raw = gzip.compress(json.dumps(bundle, sort_keys=True, separators=(",", ":")).encode(), mtime=0)
        (output / "complete-original-text.json.gz").write_bytes(bundle_raw)
        export(BASE + "/result/complete-original-text.json.gz", bundle_raw)
        evidence = {
            "source-manifest.json": complete.read("prepared/source-manifest.json"),
            "generation-cursors.json": complete.read("prepared/source/row725-cursors.json"),
            "generated-manifest.json": complete.read("prepared/source/row725-generated-manifest.json"),
            "proof-result.json": complete.read("proof/result.json"),
            "proof-commands.json": complete.read("proof/commands.json"),
            "prepare-result.json": complete.read("prepare-result.json"),
            "prove-result.json": complete.read("prove-result.json"),
            "runtime-install.json": complete.read("setup/runtime-install.json"),
            "runtime-manifest.json": runtime_raw,
            "original-job.log": log,
            "run-final.json": (output / "run-final.json").read_bytes(),
            "jobs-final.json": (output / "jobs-final.json").read_bytes(),
            "prepared-artifact.json": (output / "prepared-artifact.json").read_bytes(),
            "complete-artifact.json": (output / "complete-artifact.json").read_bytes(),
            "original-file-identities.json": (json.dumps(complete.hashes, indent=2, sort_keys=True) + "\n").encode(),
            "authentication.json": (json.dumps(result, indent=2, sort_keys=True) + "\n").encode(),
        }
        for family, records in (("native", commands), ("generation", generation)):
            directory = "proof" if family == "native" else "generation"
            raw_records = []
            for command in records:
                item = {"index": command["index"], "label": command["label"]}
                for kind in ("stdout", "stderr", "resources"):
                    rel = directory + "/" + command[kind]["path"]
                    item[kind] = {"path": rel, **complete.hashes[rel],
                                  "text": complete.read(rel).decode("utf-8")}
                raw_records.append(item)
            evidence[family + "-streams.json"] = (
                json.dumps(raw_records, indent=2, sort_keys=True) + "\n").encode()
        for name, raw in evidence.items():
            export(BASE + "/result/" + name, raw)
        export_manifest = {
            "schema": "row725-authenticated-unattached-export-v1",
            "session": result["session"], "original_head": HEAD, "original_run": RUN,
            "original_attempt": 1, "original_job": JOB, "workflow_id": WORKFLOW_ID,
            "authentication_head": result["authentication_head"],
            "authentication_run": result["authentication_run"],
            "evidence_authenticated": True, "accepted_native_row": True,
            "official_stock_accepted": False, "root_problem_proved": False,
            "lean_executed_by_authenticator": False, "refs_updated": False,
            "unattached_file_entries": entries.copy(), "file_identities": exported.copy(),
            "new_Lean_files": 30, "original_artifacts": CASES,
            "generation": generation_binding, "observed_segments": 28,
            "native_modules": 34, "native_commands": 71, "named_axiom_reports": 51,
            "scope": "original sixHoles row725 only; preserve original and peer files",
            "native_object_storage": "Exact original prepared and complete ZIPs are preserved in the authentication artifact; their independently hashed object identities are also in the compact text bundle.",
        }
        manifest_raw = (json.dumps(export_manifest, indent=2, sort_keys=True) + "\n").encode()
        save(output / "export-manifest.json", export_manifest)
        export(BASE + "/result/export-manifest.json", manifest_raw)
        made = post_git("/git/trees", {"tree": entries})
        need(re.fullmatch(r"[0-9a-f]{40}", made["sha"]) is not None, "Invalid unattached tree identity")
        result.update(export_manifest_blob=fp(manifest_raw)["git_blob"],
                      unattached_tree=made["sha"], exported_files=len(entries),
                      export_complete=True, refs_updated=False)
        print("ROW725_EXPORT_RESULT " + json.dumps({
            "manifest_blob": result["export_manifest_blob"], "unattached_tree": made["sha"],
            "files": len(entries), "accepted_native_row": True, "refs_updated": False}, sort_keys=True), flush=True)
    except BaseException as error:
        result["failure"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        for archive in archives.values():
            archive.z.close()
        save(output / "authentication-result.json", result)
        sums = []
        for path in sorted(output.rglob("*")):
            if path.is_file() and path != output / "SHA256SUMS":
                sums.append(sha(path.read_bytes()) + "  " + path.relative_to(output).as_posix() + "\n")
        (output / "SHA256SUMS").write_text("".join(sums), encoding="utf-8")
        print("ROW725_AUTHENTICATION_RESULT " + json.dumps(result, sort_keys=True), flush=True)
    return 0 if result["evidence_authenticated"] and result.get("export_complete") else 1

if __name__ == "__main__":
    raise SystemExit(main())
