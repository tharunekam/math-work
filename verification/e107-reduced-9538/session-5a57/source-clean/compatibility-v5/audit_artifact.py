"""Authenticate one original SOURCE_CLEAN artifact. Never executes Lean or archived code.
All inputs are local original downloads. --binding-sha256 must come from the
separately frozen actual-run binding; this program does not attest HTTP transport.
"""
import argparse
from datetime import datetime
import hashlib
import io
import json
from pathlib import Path, PurePosixPath as P
import re
import stat
import zipfile

PINS = json.loads("{\"session\":\"sess-20261214-0558-5a57\",\"repository\":\"tharunekam/math-work\",\"branch\":\"swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2\",\"source_commit\":\"541929eeab6ce488446aca730aa0093d5c7c83c8\",\"upstream_commit\":\"c73ac2880df97f53198524ada47b44565d33a98e\",\"driver_path\":\"verification/e107-reduced-9538/session-5a57/source-clean/check.py\",\"request_prefix\":\"verification/e107-reduced-9538/session-5a57/source-clean/\",\"driver\":{\"bytes\":22594,\"sha256\":\"84b02854e43c5655aac931875be488eabd9c1b4173c9d29fdad4a29cdfa4c3e7\",\"git_blob\":\"e19a127f450467b6e595888085683830ee124fee\"},\"configs\":{\"lean-toolchain\":{\"bytes\":25,\"sha256\":\"3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71\",\"git_blob\":\"a8afa7d1b02d96f0671eba854a8dc4b416beb473\"},\"lakefile.toml\":{\"bytes\":2409,\"sha256\":\"738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c\",\"git_blob\":\"60747447a0d682d104038a393118e7d36d334199\"},\"lake-manifest.json\":{\"bytes\":3152,\"sha256\":\"c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9\",\"git_blob\":\"fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6\"}},\"requests\":{\"3\":\"bc49a9a5e4f25a90883fc9c5f77f7cd9c06692b1d4db5ecb0428208a1f444e46\",\"4\":\"52f882fd525f0f3f4325581b01b9b1aaeb53f3b7e36722738998bb3ce2712081\"},\"workflows\":{\"3\":{\"bytes\":7885,\"sha256\":\"2aa9a34ac4c710447a395851ecde7132bb4fe44901d0165199c7dbdcb6c959c6\",\"git_blob\":\"4badb16abe284441b2793c259774063fc195f4e1\"},\"4\":{\"bytes\":7319,\"sha256\":\"7f9beb3356f89a24988ed6347b06bc80c7b940d214bd340d7526fe87dbea36a2\",\"git_blob\":\"18a22653a13fb1e82d8b4afcc4e904762ba7bdbb\"}}}")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BOUNDARY = ("FormalConjectures.ErdosProblems.\u00ab107\u00bb", "Mathlib.Logic.Relation", "Mathlib.Tactic")
CHECKS = 0


def need(ok, message):
    global CHECKS
    if not ok:
        raise ValueError(message)
    CHECKS += 1


def fingerprint_bytes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fingerprint_stream(stream, size):
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    for chunk in iter(lambda: stream.read(1048576), b""):
        count += len(chunk)
        sha.update(chunk)
        git.update(chunk)
    need(count == size, "Stream length differs")
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}


def unique_pairs(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key")
        out[key] = value
    return out


def decode(data):
    def invalid(value):
        raise ValueError("Non-finite JSON number: " + value)
    return json.loads(data, object_pairs_hook=unique_pairs, parse_constant=invalid)


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def positive(value):
    return type(value) is int and value > 0


def safe_name(name):
    need(isinstance(name, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", name) is not None,
         "Unsafe archive name")
    p = P(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name and name != ".",
         "Noncanonical archive name")
    return p


def module_path(name):
    return P(name.replace("\u00ab", "").replace("\u00bb", "").replace(".", "/"))


def absolute(value):
    p = P(value)
    need(p.is_absolute() and ".." not in p.parts and str(p) == value, "Unsafe absolute record path")
    return p


def pin(row):
    return {key: row[key] for key in ("bytes", "sha256", "git_blob")}


def valid_identity(value):
    return (set(value) == {"bytes", "sha256", "git_blob"} and positive(value["bytes"])
            and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) is not None
            and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]) is not None)


class Archive:
    def __init__(self, path, artifact):
        need(path.is_file() and not path.is_symlink(), "Missing or symlinked original ZIP")
        size = path.stat().st_size
        need(size == artifact["size_in_bytes"] and 0 < size <= 8 * 1024**3, "Original ZIP size differs")
        with path.open("rb") as f:
            self.identity = fingerprint_stream(f, size)
        need(artifact["digest"] == "sha256:" + self.identity["sha256"], "Original ZIP API digest differs")
        self.z = zipfile.ZipFile(path)
        entries = self.z.infolist()
        need(0 < len(entries) <= 4096, "Unexpected archive entry count")
        names, directories, self.files = set(), set(), {}
        for entry in entries:
            name = entry.filename[:-1] if entry.is_dir() else entry.filename
            safe_name(name)
            need(entry.filename not in names, "Duplicate ZIP entry")
            names.add(entry.filename)
            kind = stat.S_IFMT(entry.external_attr >> 16)
            need(kind in (0, stat.S_IFDIR if entry.is_dir() else stat.S_IFREG),
                 "Symlink or special ZIP entry")
            need(not entry.flag_bits & 1 and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "Encrypted or unsupported ZIP entry")
            if entry.is_dir():
                need(entry.file_size == 0, "Nonempty directory entry")
                directories.add(name)
            else:
                need(name not in self.files, "Duplicate file identity")
                self.files[name] = entry
        need(not directories.intersection(self.files), "File/directory identity collision")
        need(sum(e.file_size for e in self.files.values()) <= 12 * 1024**3, "Archive expands beyond review bound")
        for name in self.files:
            need(not any(str(p) in self.files for p in P(name).parents if str(p) != "."),
                 "File/directory prefix collision")
        sums = self.read("SHA256SUMS", 2 * 1024**2).decode()
        listed = {}
        for line in sums.splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            need(match is not None, "Malformed checksum line")
            name = match[2]
            safe_name(name)
            need(name not in listed and name != "SHA256SUMS", "Repeated or self checksum")
            listed[name] = match[1]
        need(set(listed) == set(self.files) - {"SHA256SUMS"}, "Checksum manifest is not complete")
        self.hashes = {}
        for name, entry in self.files.items():
            with self.z.open(entry) as stream:
                self.hashes[name] = fingerprint_stream(stream, entry.file_size)
            if name != "SHA256SUMS":
                need(self.hashes[name]["sha256"] == listed[name], "Archive content hash differs: " + name)

    def read(self, name, limit=8 * 1024**2):
        need(name in self.files and self.files[name].file_size <= limit, "Missing or oversized text file: " + name)
        return self.z.read(self.files[name])

    def data(self, name):
        return decode(self.read(name))

    def prefix(self, name, count):
        with self.z.open(self.files[name]) as stream:
            return stream.read(count)

    def family(self, source):
        primary = source.removesuffix(".lean") + ".olean"
        names = [name for name in self.files
                 if P(name).parent == P(primary).parent and P(name).name.startswith(P(primary).name)]
        need(primary in names and self.prefix(primary, 5) == b"olean", "Missing or invalid primary object")
        return {P(name).name: self.hashes[name] for name in sorted(names)}


def validate_metadata(binding, run, jobs, artifact):
    need(binding["schema"] == "e107-source-clean-binding/v1", "Wrong binding schema")
    need(binding["repository"] == PINS["repository"] and binding["branch"] == PINS["branch"],
         "Wrong bound repository/branch")
    need(binding["quadrant"] in (3, 4) and re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"]) is not None,
         "Wrong bound quadrant/head")
    for key in ("run_id", "run_attempt", "job_id", "workflow_id"):
        need(positive(binding[key]), "Unbound actual identity: " + key)
    q, head, rid = binding["quadrant"], binding["head_sha"], binding["run_id"]
    api = "https://api.github.com/repos/" + PINS["repository"]
    web = "https://github.com/" + PINS["repository"]
    workflow = f".github/workflows/e107-quadrant{q}-5a57.yml"
    need(run["id"] == rid and run["run_attempt"] == binding["run_attempt"]
         and run["workflow_id"] == binding["workflow_id"], "Run identity differs")
    need(run["repository"]["full_name"] == run["head_repository"]["full_name"] == PINS["repository"]
         and run["head_branch"] == PINS["branch"] and run["head_sha"] == head
         and run["head_commit"]["id"] == head and run["event"] == "push", "Run origin differs")
    need(run["path"] == workflow and run["url"] == f"{api}/actions/runs/{rid}"
         and run["html_url"] == f"{web}/actions/runs/{rid}", "Run workflow/URL differs")
    need(run["status"] == "completed" and run["conclusion"] == "success", "Original run did not succeed")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Incomplete or unexpected jobs collection")
    job = jobs["jobs"][0]
    need(job["id"] == binding["job_id"] and job["run_id"] == rid
         and job["run_attempt"] == binding["run_attempt"] and job["head_sha"] == head
         and job["head_branch"] == PINS["branch"] and job["run_url"] == run["url"]
         and job["url"] == f'{api}/actions/jobs/{binding["job_id"]}', "Actual job identity differs")
    need(job["name"] == f"quadrant{q}-source-clean" and job["status"] == "completed"
         and job["conclusion"] == "success" and job["labels"] == ["ubuntu-24.04"], "Job did not succeed")
    needed_steps = (f"Compile exact quadrant {q} graph and independently replay each candidate",
                    "Preserve source graph runtime commands objects and complete receipt")
    for name in needed_steps:
        found = [s for s in job["steps"] if s["name"] == name]
        need(len(found) == 1 and found[0]["status"] == "completed" and found[0]["conclusion"] == "success",
             "Required proof/upload step did not succeed")
    need(positive(artifact["id"]) and artifact["expired"] is False
         and artifact["name"] == f'e107-quadrant{q}-source-clean-5a57-{rid}-{binding["run_attempt"]}'
         and artifact["url"] == f'{api}/actions/artifacts/{artifact["id"]}'
         and artifact["archive_download_url"] == f'{api}/actions/artifacts/{artifact["id"]}/zip',
         "Wrong original artifact identity")
    aw = artifact["workflow_run"]
    need(aw["id"] == rid and aw["head_sha"] == head and aw["head_branch"] == PINS["branch"]
         and aw["repository_id"] == run["repository"]["id"]
         and aw["head_repository_id"] == run["head_repository"]["id"], "Artifact is from a different run")
    need(positive(artifact["size_in_bytes"]) and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]),
         "Missing original API archive identity")
    return job


def audit_positions(source, contract):
    examples = [{"type": " ".join(t.split()), "term": term} for t, term in re.findall(
        r"(?ms)^example\s*:\s*(.*?)\s*:=\s*([A-Za-z_][A-Za-z0-9_.]*)\s*$", source)]
    expected = [{"type": " ".join(r["type"].split()), "term": r["term"]} for r in contract["examples"]]
    need(examples == expected, "Literal public type examples differ")
    positions = [(i, line.removeprefix("#print axioms ")) for i, line in enumerate(source.splitlines(), 1)
                 if line.startswith("#print axioms ")]
    need([name for _, name in positions] == contract["axiom_names"], "Axiom directives differ")
    need(not any(line.startswith("#check") for line in source.splitlines()), "Unexpected audit directive")
    return positions


def diagnostics(stdout, stderr, filename, source, audit=None):
    need(stderr == b"", "Compiler stderr is not empty")
    messages = [decode(line) for line in stdout.splitlines() if line.strip()]
    need(all(m.get("severity") == "information" for m in messages), "Compiler warning/error")
    if audit is None:
        need(not any("depends on axioms:" in str(m.get("data", "")) for m in messages),
             "Unexpected axiom report outside audit")
        return messages, []
    positions = audit_positions(source, audit)
    need(len(messages) == len(positions), "Wrong audit diagnostic count")
    reports = []
    for message, (line, name) in zip(messages, positions, strict=True):
        need(P(message.get("fileName", "")).name == filename and message.get("pos") == {"line": line, "column": 0}
             and not message.get("caption"), "Axiom report source position differs")
        match = re.fullmatch(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                             str(message.get("data", "")).strip())
        need(match is not None and match[1] == name, "Wrong named recursive axiom report")
        axioms = [x.strip() for x in (match[2] or "").split(",") if x.strip()]
        need(set(axioms) <= ALLOWED, "Unapproved recursive axiom")
        reports.append({"name": name, "axioms": axioms, "message": message})
    return messages, reports


def verify(binding, request, controls, run, jobs, artifact, archive):
    q = binding["quadrant"]
    job = validate_metadata(binding, run, jobs, artifact)
    need(request["enabled"] is True and request["quadrant"] == q, "Wrong enabled request")
    normalized = dict(request, enabled=False)
    need(hashlib.sha256(canonical(normalized)).hexdigest() == PINS["requests"][str(q)],
         "Request differs from independently reviewed contract")
    workflow = f".github/workflows/e107-quadrant{q}-5a57.yml"
    request_path = PINS["request_prefix"] + f"quadrant{q}.request.json"
    need(set(controls) == {PINS["driver_path"], request_path, workflow}, "Wrong supplied controls")
    control_pins = {name: fingerprint_bytes(data) for name, data in controls.items()}
    need(control_pins[PINS["driver_path"]] == PINS["driver"]
         and control_pins[workflow] == PINS["workflows"][str(q)], "Reviewed driver/workflow differs")
    need(control_pins == binding["controls"], "Enabled controls differ from frozen binding")
    for name, data in controls.items():
        need(archive.read("provenance/" + name) == data, "Archived executing control differs")
    need(archive.read("setup/workflow.yml") == controls[workflow], "Setup workflow differs")
    receipt = archive.data("receipt.json")
    need(receipt["schema"] == "e107-source-clean-quadrant-receipt-v1" and receipt["session"] == PINS["session"]
         and receipt["mode"] == "SOURCE_CLEAN" and receipt["complete"] is True
         and receipt["quadrant_proved"] is True and receipt["failure"] is None, "Incomplete native receipt")
    for name in ("official_stock_accepted", "peer_artifact_reused", "root_problem_proved", "publication_performed"):
        need(receipt[name] is False, "Receipt claims an unowned acceptance")
    need(receipt["github_sha"] == receipt["driver_commit"] == binding["head_sha"]
         and receipt["github_run_id"] == str(binding["run_id"])
         and receipt["github_run_attempt"] == str(binding["run_attempt"]), "Receipt run identity differs")
    need(receipt["source_commit"] == PINS["source_commit"] and receipt["upstream_commit"] == PINS["upstream_commit"]
         and receipt["control_pins"] == control_pins, "Receipt source/control pins differ")
    for key in ("quadrant", "theorem", "target", "execution", "modules"):
        need(receipt[key] == request[key], "Receipt contract differs: " + key)
    need(receipt["audit_contract"] == request["audit"], "Receipt audit contract differs")
    rows, runtime, cmds = request["modules"], request["runtime"], receipt["commands"]
    need(len(rows) == {3: 27, 4: 20}[q] and len(cmds) == 1 + 2 * len(rows)
         and receipt["native_module_count"] == len(rows), "Incomplete command/module inventory")
    need(receipt["literal_type_examples"] == len(request["audit"]["examples"]) == {3: 5, 4: 4}[q],
         "Literal-type count differs")
    need(set(receipt["native"]) == {r["module"] for r in rows}, "Wrong native record inventory")
    formal, build = absolute(cmds[0]["cwd"]), absolute(cmds[1]["cwd"])
    need(formal.name == "formal" and build.parts[-2:] == ("native", "build")
         and build.parent.parent.name == "result", "Unexpected runtime/build path layout")
    output, sdk = build.parent.parent, build.parent.parent.parent / "lean-4.33.1-linux"
    for name, expected in PINS["configs"].items():
        need(archive.hashes["runtime/" + name] == expected, "Pinned runtime configuration differs")
    lock = archive.data("runtime/lake-manifest.json")
    packages = lock["packages"]
    need(receipt["runtime"]["pins"] == runtime and receipt["runtime"]["packages"] == packages,
         "Runtime package identities differ")
    version = receipt["runtime"]["version"]
    need("version 4.33.1," in version and runtime["lean_commit"] in version
         and archive.read("setup/lean-version.txt").decode().strip() == version, "Runtime version differs")
    allowed_roots = {formal / ".lake/build/lib/lean", sdk / "lib/lean"}
    allowed_roots.update(formal / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in packages)
    raw_roots = [absolute(s) for s in receipt["native_search_roots_reported"]]
    roots = [absolute(s) for s in receipt["native_search_roots"]]
    need(raw_roots[0] == build and roots == list(dict.fromkeys(raw_roots))
         and all(p in allowed_roots for p in roots[1:]) and build not in roots[1:], "Foreign search root")
    need(sdk / "lib/lean" in roots and formal / ".lake/build/lib/lean" in roots, "Missing pinned search root")
    boundaries = receipt["external_imports_before"]
    need(set(boundaries) == set(BOUNDARY), "Incomplete runtime boundary records")
    for name, rec in boundaries.items():
        root = formal / (".lake/build/lib/lean" if name.startswith("FormalConjectures.")
                         else ".lake/packages/mathlib/.lake/build/lib/lean")
        primary = root / module_path(name).with_suffix(".olean")
        need(root in roots and rec["path"] == str(primary) and primary.name in rec["objects"],
             "Runtime boundary origin differs")
        need(all(P(n).name == n and n.startswith(primary.name) and valid_identity(fp)
                 for n, fp in rec["objects"].items()), "Invalid boundary object identity")
    native_files, family_by_module, compiled, final_reports = set(), {}, set(), []
    last_utc = None

    def command(record, label, argv, cwd, timeout):
        nonlocal last_utc
        need(record["label"] == label and record["argv"] == argv and record["cwd"] == str(cwd),
             "Exact command differs: " + label)
        need(record["completed"] is True and type(record["exit_code"]) is int and record["exit_code"] == 0
             and record["timeout_seconds"] == timeout and record["kill_grace_seconds"] == 30,
             "Incomplete or failed command")
        need(type(record["seconds"]) in (int, float) and 0 <= record["seconds"] <= timeout + 90,
             "Invalid command duration")
        stamp = datetime.fromisoformat(record["utc"])
        need(stamp.tzinfo is not None and (last_utc is None or stamp >= last_utc), "Unordered command timestamps")
        last_utc = stamp
        need(record == archive.data("raw/" + label + ".json"), "Raw command record differs")
        expected = ["/usr/bin/time", "-v", "-o", str(output / "raw" / (label + ".resources")),
                    "timeout", "--kill-after=30s", str(timeout) + "s", *argv]
        need(record["executed_argv"] == expected, "Timed command wrapper differs")
        streams = {}
        for kind in ("stdout", "stderr", "resources"):
            path = "raw/" + label + "." + kind
            need(record[kind] == path and record[kind + "_sha256"] == archive.hashes[path]["sha256"],
                 "Raw command stream hash differs")
            streams[kind] = archive.read(path)
        need(re.findall(rb"(?m)^\s*Exit status:\s*(\d+)\s*$", streams["resources"]) == [b"0"],
             "Resource receipt does not report exit 0")
        return streams

    command(cmds[0], "pinned-formal-base",
            [str(sdk / "bin/lake"), "build", "FormalConjectures.ErdosProblems.\u00ab107\u00bb"], formal, 1200)
    for i, row in enumerate(rows):
        name = row["module"]
        path = "native/build/" + str(module_path(name).with_suffix(".lean"))
        native_files.add(path)
        need(archive.hashes[path] == pin(row), "Exact source bytes differ: " + name)
        source = archive.read(path, 524288).decode()
        need(re.findall(r"(?m)^import[ \t]+(\S+)[ \t]*$", source) == row["imports"], "Source import graph differs")
        family = archive.family(path)
        family_by_module[name] = family
        native_files.update(str(P(path).parent / filename) for filename in family)
        record = receipt["native"][name]
        need(record["complete"] is True and record["source"] == pin(row) and record["objects"] == family,
             "Native source/object family record differs")
        expected_imports = {}
        for dep in row["imports"]:
            if dep in boundaries:
                expected_imports[dep] = boundaries[dep]
            else:
                need(dep in compiled, "Forward or unresolved native import")
                expected_imports[dep] = {"path": str(build / module_path(dep).with_suffix(".olean")),
                                         "objects": family_by_module[dep]}
        need(record["imports"] == expected_imports, "Native direct-import family differs")
        compiler, kernel = cmds[1 + 2*i:3 + 2*i]
        need(record["compiler"] == compiler and record["kernel"] == kernel, "Native command link differs")
        rel = module_path(name)
        streams = command(compiler, "native-" + name + "-compiler",
                          [str(sdk / "bin/lean"), *request["execution"]["strict_compiler_flags"],
                           "-o", str(rel.with_suffix(".olean")), str(rel.with_suffix(".lean"))], build, 1800)
        audit = request["audit"] if name == request["audit"]["module"] else None
        messages, reports = diagnostics(streams["stdout"], streams["stderr"], P(path).name, source, audit)
        need(record["diagnostics"] == messages and record["axiom_reports"] == reports, "Compiler diagnostic record differs")
        streams = command(kernel, "native-" + name + "-kernel",
                          [str(sdk / "bin/leanchecker"), "-v", name], build, 1800)
        need(streams["stderr"] == b"" and streams["stdout"].decode().strip() == "replaying " + name,
             "Independent kernel replay output differs")
        compiled.add(name)
        if audit is not None:
            final_reports = reports
    need({p for p in archive.files if p.startswith("native/build/")} == native_files,
         "Unexpected candidate source/object inventory")
    need(receipt["recursive_axiom_reports"] == final_reports
         and [r["name"] for r in final_reports] == request["audit"]["axiom_names"], "Final recursive audit differs")
    need(request["audit"]["examples"][-1] == {"term": request["theorem"], "type": request["target"]},
         "Final literal target differs")
    return {"quadrant": q, "theorem": request["theorem"], "target": request["target"],
            "source_commit": PINS["source_commit"], "upstream_commit": PINS["upstream_commit"],
            "native_module_count": len(rows), "command_count": len(cmds), "control_pins": control_pins,
            "literal_type_examples": len(request["audit"]["examples"]), "recursive_axiom_reports": final_reports,
            "runtime_boundary_scope": "Recorded boundary identities and direct-import equality authenticated through the pinned successful driver; omitted runtime object bytes were not independently rehashed.",
            "job_id": job["id"], "artifact_id": artifact["id"], "archive": archive.identity}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("zip", "run", "jobs", "artifact", "binding", "request", "driver", "workflow", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--binding-sha256", required=True)
    args = parser.parse_args()
    report = {"schema": "e107-source-clean-original-artifact-audit/v1", "session": PINS["session"],
              "accepted_native_quadrant": False, "official_stock_accepted": False,
              "root_problem_proved": False, "publication_performed": False,
              "lean_executed_by_reader": False, "failure": None}
    try:
        need(re.fullmatch(r"[0-9a-f]{64}", args.binding_sha256) is not None, "Missing immutable binding digest")
        paths = {n: getattr(args, n) for n in ("run", "jobs", "artifact", "binding", "request", "driver", "workflow")}
        data = {}
        for name, path in paths.items():
            need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 2 * 1024**2,
                 "Missing, symlinked or oversized local input")
            data[name] = path.read_bytes()
        report["reader_identity"] = fingerprint_bytes(Path(__file__).read_bytes())
        report["input_pins"] = {n: fingerprint_bytes(v) for n, v in data.items()}
        need(report["input_pins"]["binding"]["sha256"] == args.binding_sha256, "Frozen binding digest differs")
        binding, request, run, jobs, artifact = [decode(data[n]) for n in ("binding", "request", "run", "jobs", "artifact")]
        validate_metadata(binding, run, jobs, artifact)
        q = binding["quadrant"]
        controls = {PINS["driver_path"]: data["driver"],
                    PINS["request_prefix"] + f"quadrant{q}.request.json": data["request"],
                    f".github/workflows/e107-quadrant{q}-5a57.yml": data["workflow"]}
        archive = Archive(args.zip, artifact)
        report.update(verify(binding, request, controls, run, jobs, artifact, archive))
        report.update(accepted_native_quadrant=True, binding=binding,
                      run_url=run["html_url"], run_attempt=binding["run_attempt"])
    except Exception as error:
        report["failure"] = str(error)
    report["passed_assertions"] = CHECKS
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"accepted_native_quadrant": report["accepted_native_quadrant"],
                      "passed_assertions": CHECKS, "failure": report["failure"]}))
    return 0 if report["accepted_native_quadrant"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
