#!/usr/bin/env python3
"""Independently authenticate the completed E107 7759 Init-only assembly artifact.

This program does not invoke Lean, import the hosted driver, extract proof
objects, or promote the local literal proposition to canonical stock acceptance.
The separately fetched GitHub API files are trust inputs; they are never read
from the artifact they authenticate. All archive members are rehashed, including
the eight embedded original ZIPs, with only one embedded ZIP held in memory.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tarfile
import traceback
import zipfile

RUN = 48904753366
JOB = 150404656069
HEAD = "677ead86ea36793d4bf3202e2ffe6838e5ab1ace"
ARTIFACT = 16586916231
ZIP_SHA = "55a925c48ab66618200fcd9f96cf1c702ba9b95293dccfa075875e347c3fc765"
ZIP_BYTES = 67002659
WORKFLOW = ".github/workflows/swarm-e107-assembly-7759.yml"
HISTORICAL = "fdee07216d7c3e2963aa9a13d48065ce57802b6a"
ORIGINAL_RUN = 48875883763
ORIGINAL_SOURCE = "2c5ca191a5326ece13f334c262bce79f8d816863"
ORIGINAL_EVENT = "7f4de5a3cebf18f726dabd28ffbdbf54434ecde3"
REPOSITORY = "tharunekam/math-work"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
SESSION = "sess-20261211-2248-l8f5"
HOST_ROOT = "/home/runner/work/math-work/math-work"
STAGE = HOST_ROOT + "/stage-e107-7759"
SDK = "/home/runner/work/_temp/lean-4.33.1-linux"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir")
FLAGS = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"]
NEW_FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
EXPECTED_NAMES = [
    "E107SemanticAssembly7759.remaining_refuted",
    "E107SemanticAssembly7759.all990_refuted",
    "E107SemanticAssembly7759.rows_false",
    "E107SemanticAssembly7759.literal_registered_H2",
    "E107AssemblySignatures7759.exact_all990",
    "E107AssemblySignatures7759.exact_literal_H2",
]
PINS = {
    "verify.py": {"bytes": 39012, "sha256": "af58b8c5790ddb06911de8939b5463a9e379a8205fe2b6f2e18bdda7d47f55b7", "git_blob": "8476bd7bacc1ee9103ad6789bd96ce923451e679"},
    "inputs.json": {"bytes": 110349, "sha256": "44a22993bc644ab85180123fa41441a085fb7c6cfe795a9dceea99cde6edbfcb", "git_blob": "8ae0e414e455c3992ca8eef353f5b16c9b744212"},
    "workflow.yml": {"bytes": 15931, "sha256": "51a04da848270ccf5745c06f3388400063ded9b402b197a7cbe7329f84f12bc8", "git_blob": "0f5d4284cd5fc10a8a2a0cded4da3af1a218091e"},
    "Residual808.lean": {"bytes": 4907, "sha256": "d0fa5b214a54e510f439153152b6e3f63b7a2cac395850132d2e8d83e0c040db", "git_blob": "d2604ac2f9dc175e8ebc2612c84c2ebed4d9f4b4"},
    "Complete.lean": {"bytes": 1870, "sha256": "cd0e5fb4b9541f219029d3477ad3f8fbabf1d3a2422b2c4ebd9ee2900be5d11c", "git_blob": "e58ca85639bc29c2288cdc0dcb20077d601df417"},
    "Signatures7759.lean": {"bytes": 2318, "sha256": "06d662d349805139099db6f0a8d0c868ec2a165f81f17e729429436af31ee365", "git_blob": "42158d181d9afb818018c66bdf14dbba4dd6d0e7"},
    "legacy-workflow.yml": {"bytes": 7078, "sha256": "98f81a912ac3e6691a236e12fb8ee1b7207fb71c6f4f3a006655635467a958e2", "git_blob": "90fab6fea02d90fb0cfa1cddcaca36861839508f"},
}
SUPPLEMENTS = {
    "inputs/harness/.github/workflows/swarm-e107-assembly-7759.yml": ("workflow.yml", HEAD, WORKFLOW),
    "inputs/historical/.github/workflows/e107-direct-bank-3823.yml": ("legacy-workflow.yml", HISTORICAL, ".github/workflows/e107-direct-bank-3823.yml"),
}
AXIOM_RE = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", re.S)


def need(value, reason):
    if not value:
        raise ValueError(reason)


def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def loads(data):
    return json.loads(data, object_pairs_hook=pairs)


def read_json(path):
    return loads(Path(path).read_bytes())


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def match(actual, expected, what):
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            need(actual[key] == expected[key], f"{what}: {key} mismatch")


def safe(path):
    p = PurePosixPath(path)
    need(isinstance(path, str) and path and not p.is_absolute() and ".." not in p.parts
         and "\\" not in path and p.as_posix() == path and path != ".", "Unsafe archive path: " + str(path))
    return path


def file_id(path):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "Missing/nonregular input: " + str(path))
    size = path.stat().st_size
    h256, h1 = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    n = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            n += len(chunk)
            h256.update(chunk)
            h1.update(chunk)
    need(n == size, "Input changed while hashing: " + str(path))
    return {"bytes": n, "sha256": h256.hexdigest(), "git_blob": h1.hexdigest()}


def stamp(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def axiom_reports(data, names=None):
    text = data.decode("utf-8") if isinstance(data, bytes) else data
    result, pos = {}, 0
    for m in AXIOM_RE.finditer(text):
        need(not text[pos:m.start()].strip(), "Unparsed bytes before axiom report")
        name = m[1]
        need(name not in result, "Duplicate axiom report " + name)
        axioms = [x.strip() for x in m[2].split(",")] if m[2] else []
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED, "Nonstandard/duplicate axiom " + name)
        result[name] = axioms
        pos = m.end()
    need(not text[pos:].strip(), "Unparsed bytes after axiom report")
    if names is not None:
        need(list(result) == names, "Axiom report names/order mismatch")
    return result


def inline_reports(data, references):
    result = axiom_reports(data)
    need(len(result) == len(references), "Inline report count mismatch")
    for actual, reference in zip(result, references):
        need(actual == reference or actual.endswith("." + reference), "Inline name did not resolve: " + reference)
    return result


class Archive:
    """Stream every member; retain only its identity and requested text bytes."""
    def __init__(self, archive, label, supplements=None):
        self.z = archive
        self.label = label
        self.supplements = supplements or {}
        self.members = {}
        self.ids = {}
        for info in self.z.infolist():
            need(not info.is_dir(), label + ": unexpected directory entry")
            name = safe(info.filename)
            need(name not in self.members, label + ": duplicate member " + name)
            need(not stat.S_ISLNK(info.external_attr >> 16), label + ": symlink " + name)
            need(not info.flag_bits & 1, label + ": encrypted member " + name)
            self.members[name] = info

    def data(self, name):
        if name in self.supplements:
            need(name not in self.members, "Supplement would replace an actual ZIP member")
            return self.supplements[name]
        need(name in self.members, self.label + ": missing " + name)
        return self.z.read(name)

    def json(self, name):
        return loads(self.data(name))

    def text(self, name):
        return self.data(name).decode("utf-8")

    def ident(self, name):
        if name in self.supplements:
            return identity(self.data(name))
        if name not in self.ids:
            need(name in self.members, self.label + ": missing " + name)
            size = self.members[name].file_size
            h256, h1 = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
            count = 0
            with self.z.open(name) as stream:
                for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                    count += len(chunk)
                    h256.update(chunk)
                    h1.update(chunk)
            need(count == size, self.label + ": expanded size changed")
            self.ids[name] = {"bytes": count, "sha256": h256.hexdigest(), "git_blob": h1.hexdigest()}
        return self.ids[name]

    def check(self, name, expected):
        result = self.ident(name)
        match(result, expected, self.label + ": " + name)
        return result

    def all_ids(self):
        for name in sorted(self.members):
            self.ident(name)
        return dict(sorted(self.ids.items()))


class Audit:
    def __init__(self, root, zip_path, output):
        self.root = root
        self.zip_path = zip_path
        self.output = output
        self.command_inventory = []
        self.nested_inventories = {}
        self.nested_modules = []
        self.nested_audits = []
        self.original_command_counts = {"compile": 0, "kernel": 0, "axioms": 0}
        self.api = {name: read_json(root / "api" / (name + ".json"))
                    for name in ("run", "jobs", "artifacts", "original-run", "original-artifacts")}
        for filename, pin in PINS.items():
            match(file_id(root / "inputs" / filename), pin, "independently retrieved " + filename)
        self.m = read_json(root / "inputs/inputs.json")
        self.rows = {x["module"]: x for x in self.m["modules"]}

    def api_binding(self):
        run = self.api["run"]
        need(run["id"] == RUN and run["run_attempt"] == 1 and run["head_sha"] == HEAD
             and run["head_branch"] == BRANCH and run["path"] == WORKFLOW
             and run["status"] == "completed" and run["conclusion"] == "success", "Actual assembly run mismatch")
        need(run["url"] == f"https://api.github.com/repos/{REPOSITORY}/actions/runs/{RUN}", "Wrong run repository")
        jobs = self.api["jobs"]["jobs"]
        need(len(jobs) == 1, "Unexpected assembly job coverage")
        job = jobs[0]
        need(job["id"] == JOB and job["run_id"] == RUN and job["name"] == "assembly"
             and job["status"] == "completed" and job["conclusion"] == "success", "Actual assembly job did not succeed")
        need(all(x["status"] == "completed" and x["conclusion"] == "success" for x in job["steps"]), "Incomplete/failed job step")
        for name in ("Authenticate original artifacts and verify missing assembly", "Preserve complete attempt including failure streams"):
            need(sum(x["name"] == name for x in job["steps"]) == 1, "Missing required job step")
        artifacts = self.api["artifacts"]["artifacts"]
        need(len(artifacts) == 1, "Unexpected assembly artifact coverage")
        a = artifacts[0]
        need(a["id"] == ARTIFACT and a["name"] == f"e107-assembly-7759-{HEAD}-1"
             and a["size_in_bytes"] == ZIP_BYTES and a["digest"] == "sha256:" + ZIP_SHA
             and a["expired"] is False and a["workflow_run"]["id"] == RUN
             and a["workflow_run"]["head_sha"] == HEAD, "Independent artifact API binding mismatch")
        self.zip_identity = file_id(self.zip_path)
        match(self.zip_identity, {"bytes": ZIP_BYTES, "sha256": ZIP_SHA}, "actual assembly ZIP")
        original = self.api["original-run"]
        need(original["id"] == ORIGINAL_RUN and original["run_attempt"] == 1
             and original["head_sha"] == ORIGINAL_EVENT and original["status"] == "completed"
             and original["conclusion"] == "success"
             and original["path"] == ".github/workflows/e107-direct-bank-3823.yml", "Original run provenance mismatch")
        need(original["url"] == f"https://api.github.com/repos/{REPOSITORY}/actions/runs/{ORIGINAL_RUN}", "Wrong original repository")
        original_artifacts = self.api["original-artifacts"]["artifacts"]
        self.old_api = {x["id"]: x for x in original_artifacts}
        need(len(self.old_api) == len(original_artifacts) == 8, "Original eight-artifact API coverage mismatch")
        need(set(self.old_api) == {x["artifact_id"] for x in self.m["artifacts"]}, "Original artifact IDs differ")
        for binding in self.m["artifacts"]:
            a = self.old_api[binding["artifact_id"]]
            need(a["size_in_bytes"] == binding["expected_bytes"] and a["digest"] == "sha256:" + binding["sha256"]
                 and a["expired"] is False and a["workflow_run"]["id"] == ORIGINAL_RUN
                 and a["workflow_run"]["head_sha"] == ORIGINAL_EVENT, "Independent original artifact digest mismatch")

    def outer_inventory(self, outer):
        self.a = outer
        need(len(outer.members) == 605 and sum(x.file_size for x in outer.members.values()) == 99062140, "Outer archive inventory changed")
        listing = outer.json("files.json")["files"]
        need(set(listing) - set(outer.members) == set(SUPPLEMENTS)
             and set(outer.members) - set(listing) == {"files.json"}, "Outer inventory differs beyond two explicitly supplied hidden workflows")
        need(set(outer.supplements) == set(SUPPLEMENTS), "Two pinned independent workflow supplements are required")
        for name, pin in listing.items():
            outer.check(name, pin)
        outer.ident("files.json")
        self.r = outer.json("receipt.json")
        r, m = self.r, self.m
        need(r["schema"] == "e107-7759-authenticated-assembly-v1"
             and r["status"] == "PASS_AUTHENTICATED_INIT_ONLY_ASSEMBLY"
             and r["session"] == m["session"] == "sess-20261211-2243-7759", "Assembly receipt schema/status mismatch")
        need(r["stock_verdict"] is None and r["canonical_parent_imported"] is False
             and r["fresh_all_imports_replayed"] is False and r["scope"] == m["scope"], "Scope marker changed")
        need(r["evidence_commit"] == HEAD and r["historical_commit"] == HISTORICAL, "Receipt commit mismatch")
        need(stamp(self.api["run"]["created_at"]) <= stamp(r["started_utc"]) <= stamp(r["finished_utc"])
             <= stamp(self.api["run"]["updated_at"]), "Receipt timestamps outside actual run")
        need(m["immutable_base"] == HISTORICAL and m["original_source"] == ORIGINAL_SOURCE
             and m["original_event"] == ORIGINAL_EVENT and m["original_run"] == ORIGINAL_RUN
             and m["artifact_repository"] == REPOSITORY, "Manifest commit/run pins changed")
        need(m["compiler_flags"] == FLAGS and m["new_source_flags"] == NEW_FLAGS
             and m["native_timeout_seconds"] == 1200 and set(m["allowed_axioms"]) == ALLOWED
             and m["new_named_axioms"] == EXPECTED_NAMES, "Manifest flags/axioms changed")
        need(len(self.rows) == len(m["modules"]) == 144 and len(set(m["compile_order"])) == 53
             and len(m["compile_order"]) == 53 and len(set(m["reuse_modules"])) == 91
             and len(m["reuse_modules"]) == 91 and not set(m["compile_order"]) & set(m["reuse_modules"])
             and set(m["compile_order"]) | set(m["reuse_modules"]) == set(self.rows), "144 = 91 + 53 graph partition mismatch")

    def current_command(self, row, label, argv, cwd, timeout, native=False):
        a = self.a
        need(row["label"] == label and row["argv"] == argv and row["cwd"] == cwd
             and row["timeout_seconds"] == timeout and row["exit_code"] == 0
             and not row.get("timed_out", False), "Changed/failed assembly command " + label)
        need(stamp(row["started_utc"]) <= stamp(row["finished_utc"])
             and row["elapsed_seconds"] >= 0 and row["max_rss_kib"] >= 0, "Invalid command measurements")
        if native:
            need(row["native_environment"] == {"LEAN_PATH": STAGE, "LEAN_SRC_PATH": STAGE, "LEAN_NUM_THREADS": "1"}, "Unexpected current Lean environment")
        else:
            need("native_environment" not in row, "Native environment unexpectedly attributed to Git/API command")
        expected_stdout = (f"original-artifacts/shard-{label.split('-')[1]}.zip"
                           if re.fullmatch(r"artifact-\d-download", label) else f"commands/{label}.stdout")
        for field in ("stdout", "stderr", "resources"):
            pin = row[field + "_identity"]
            path = expected_stdout if field == "stdout" else f"commands/{label}." + ("resources.json" if field == "resources" else "stderr")
            need(pin["path"] == path, "Command log path changed")
            if field != "resources":
                need(row[field] == path, "Command stream alias mismatch")
            a.check(path, pin)
        usage = a.json(row["resources_identity"]["path"])
        need(usage["observer"] == "os.wait4 direct child" and usage["max_rss_kib"] == row["max_rss_kib"]
             and usage["user_seconds"] >= 0 and usage["system_seconds"] >= 0, "Current raw resource receipt mismatch")
        if native:
            need(a.data(row["stderr"]) == b"", "Native stderr is not empty")
        self.command_inventory.append({"origin_run": RUN, **row})
        return a.data(row["stdout"])

    def source_runtime_commands(self):
        a, m, r = self.a, self.m, self.r
        cs = r["commands"]
        labels = ["evidence-head", "historical-head", "historical-tree", "evidence-tree", "lean-version"]
        for i in range(8):
            labels += [f"artifact-{i}-metadata", f"artifact-{i}-download"]
        for name in m["compile_order"]:
            labels += ["compile-" + name, "kernel-" + name]
        labels += ["new-named-axioms"]
        need(len(cs) == 128 and [x["label"] for x in cs] == labels, "Exact 128-command sequence incomplete")
        self.cs = dict(zip(labels, cs))
        for origin, pin in (("evidence", HEAD), ("historical", HISTORICAL)):
            result = self.current_command(self.cs[origin + "-head"], origin + "-head", ["git", "rev-parse", "HEAD"], HOST_ROOT + "/" + origin, 60)
            need(result == (pin + "\n").encode(), "Actual checkout HEAD mismatch")
        trees = {}
        for origin in ("historical", "evidence"):
            paths = [x["path"] for x in m["modules"] if x["origin"] == origin]
            paths += [x["path"] for x in m["historical_inputs"]] if origin == "historical" else m["harness_paths"] + [m["workflow_path"]]
            result = self.current_command(self.cs[origin + "-tree"], origin + "-tree", ["git", "ls-tree", "-rz", "HEAD", "--", *sorted(set(paths))], HOST_ROOT + "/" + origin, 60)
            tree = {}
            for raw in result.split(b"\0"):
                if not raw:
                    continue
                meta, path = raw.split(b"\t", 1)
                mode, kind, blob = meta.decode().split()
                path = path.decode()
                need(kind == "blob" and mode in ("100644", "100755") and path not in tree, "Invalid/duplicate Git tree row")
                tree[path] = blob
            need(set(tree) == set(paths), "Committed Git tree paths incomplete")
            trees[origin] = tree
        need(set(r["harness"]) == set(m["harness_paths"]) | {WORKFLOW}, "Harness inventory mismatch")
        for path, pin in r["harness"].items():
            archive_path = "inputs/harness/" + path
            need(pin["path"] == archive_path, "Harness archive path mismatch")
            a.check(archive_path, pin)
            a.check(archive_path, {"git_blob": trees["evidence"][path]})
            basename = PurePosixPath(path).name
            if basename in ("verify.py", "inputs.json", "workflow.yml") or path == WORKFLOW:
                independent = "workflow.yml" if path == WORKFLOW else basename
                a.check(archive_path, PINS[independent])
                need(a.data(archive_path) == (self.root / "inputs" / independent).read_bytes(), "Harness differs from independently retrieved Git bytes")
        need(a.data("inputs/harness/" + WORKFLOW) == a.data("inputs/harness/" + m["driver_path"].rsplit("/", 1)[0] + "/workflow.yml"), "Workflow self-copy mismatch")
        a.check("inputs/harness/" + m["inventory_provenance"]["path"], m["inventory_provenance"]["identity"])
        self.hist = {}
        self.hist_bytes = {}
        for pin in m["historical_inputs"]:
            path = "inputs/historical/" + pin["path"]
            a.check(path, pin)
            need(trees["historical"][pin["path"]] == pin["git_blob"], "Historical committed blob mismatch")
            data = a.data(path)
            self.hist_bytes[pin["key"]] = data
            self.hist[pin["key"]] = loads(data) if pin["path"].endswith(".json") else data
        need(set(r["sources"]) == set(self.rows), "Source receipt coverage mismatch")
        need({x for x in a.members if x.startswith("sources/")} == {"sources/" + x["stage_path"] for x in self.rows.values()} | {"sources/Audit7759.lean"}, "Actual source archive inventory mismatch")
        for name, row in self.rows.items():
            path = "sources/" + row["stage_path"]
            info = a.check(path, row)
            need(trees[row["origin"]][row["path"]] == row["git_blob"], "Committed source blob mismatch " + name)
            need(r["sources"][name] == {"repository_path": row["path"], "origin": row["origin"], "staged_path": row["stage_path"], **info}, "Source receipt identity mismatch " + name)
            source = a.text(path)
            imports = re.findall(r"^(?:public\s+)?import\s+([^\n]+)$", source, re.M)
            references = re.findall(r"^#print\s+axioms\s+(\S+)\s*$", source, re.M)
            need(imports == row["imports"] and references == row["inline_audits"], "Source import/inline inventory mismatch " + name)
            need(all(x in self.rows or x == "Init" or x.startswith("Init.") for x in imports), "Source import outside bound Init closure")
            need(re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", source) is None, "Forbidden proof token in " + name)
            if row["origin"] == "evidence":
                expected = [x.rsplit(".", 1)[-1] for x in row["public_theorems"]]
                need(re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", source, re.M) == expected, "New public declaration inventory mismatch")
                a.check(path, PINS[PurePosixPath(row["stage_path"]).name])
        compiled = set(m["reuse_modules"])
        for name in m["compile_order"]:
            need(all(x in compiled or x == "Init" or x.startswith("Init.") for x in self.rows[name]["imports"]), "Fresh module order omits dependency")
            compiled.add(name)
        need(compiled == set(self.rows), "Final graph closure incomplete")
        toolchain = m["toolchain"]
        need(toolchain["version"] == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
             and toolchain["archive_sha256"] == "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
             and toolchain["archive_bytes"] == 570405234, "Official runtime pin mismatch")
        version = self.current_command(self.cs["lean-version"], "lean-version", [SDK + "/bin/lean", "--version"], STAGE, 60, True)
        need(version.decode().strip() == r["lean_version"] == toolchain["version"], "Actual compiler version mismatch")
        need(set(r["runtime_binaries"]) == {"lean", "leanchecker"}, "Runtime binary inventory incomplete")
        for name in ("lean", "leanchecker"):
            need(r["runtime_binaries"][name]["sha256"] == toolchain[name + "_binary_sha256"], "Actual hosted binary hash mismatch")
        expected_setup = {"expected-archive-sha256.txt", "gh-version.txt", "lean-version.txt", "native-binaries.sha256", "runner-meminfo.txt", "runner-uname.txt", "toolchain-archive-check.log"}
        need(set(r["setup_files"]) == expected_setup and {x[6:] for x in a.members if x.startswith("setup/")} == expected_setup, "Runtime setup inventory mismatch")
        for name, info in r["setup_files"].items():
            a.check("setup/" + name, info)
        need(a.text("setup/expected-archive-sha256.txt").strip() == toolchain["archive_sha256"], "Wrong archive hash observation")
        need(a.text("setup/toolchain-archive-check.log") == "/home/runner/work/_temp/lean-4.33.1-linux.tar.zst: OK\n", "Runtime archive digest check failed")
        need(a.text("setup/lean-version.txt") == version.decode(), "Workflow/compiler version disagreement")
        expected_binary_lines = "".join(toolchain[name + "_binary_sha256"] + "  " + SDK + "/bin/" + name + "\n" for name in ("lean", "leanchecker"))
        need(a.text("setup/native-binaries.sha256") == expected_binary_lines, "Workflow runtime binary hashes differ")

    def old_command(self, archive, command, prefix, module, phase, expected_argv):
        need(command["phase"] == phase and command["command"] == expected_argv and command["cwd"] == prefix + "proof/base"
             and command["exit"] == 0 and not command.get("timed_out", False) and command["no_error_diagnostic"] is True
             and command["timeout_seconds"] == 1800, "Original command changed/failed " + module + "." + phase)
        need(command["environment"] == {"PATH_prefix": SDK + "/bin", "LEAN_PATH": prefix + "proof/base", "LEAN_SRC_PATH": prefix + "proof/base"}, "Original native environment mismatch")
        need(command["resource_observer"] == "Python os.wait4", "Original resource observer mismatch")
        for key in ("stdout", "stderr", "resources"):
            ref = command[key]
            relative = self.old_path(ref, prefix)
            archive.check(relative, ref)
            suffix = "time" if key == "resources" else key
            need(relative == f"proof/evidence/logs/{module}.{phase}.{suffix}", "Original raw command stream path mismatch")
        need(archive.data(self.old_path(command["stderr"], prefix)) == b"", "Original native stderr is not empty")
        resources = archive.json(self.old_path(command["resources"], prefix))
        need(resources["observer"] == "os.wait4 direct child resource usage" and resources["max_rss_kib"] == command["max_rss_kib"]
             and resources["user_seconds"] >= 0 and resources["system_seconds"] >= 0, "Original resource data mismatch")
        need(stamp(command["started_utc"]) <= stamp(command["finished_utc"]) and command["elapsed_seconds"] >= 0, "Original command timing mismatch")
        need(archive.json(f"proof/evidence/commands/{module}.{phase}.json") == command, "Duplicated original command receipt mismatch")
        self.original_command_counts[phase] += 1
        self.command_inventory.append({"origin_run": ORIGINAL_RUN, "shard": int(prefix.split("shard-")[1].split("/")[0]), "module": module, **command})
        return archive.data(self.old_path(command["stdout"], prefix))

    @staticmethod
    def old_path(reference, prefix):
        need(reference["path"].startswith(prefix), "Original receipt points outside shard")
        return safe(reference["path"][len(prefix):])

    def old_axioms(self, archive, command, prefix, module, names):
        source_path = self.old_path(command["audit_source"], prefix)
        archive.check(source_path, command["audit_source"])
        source = "import " + module + "\n\n" + "".join("#print axioms " + name + "\n" for name in names)
        need(archive.text(source_path) == source, "Original named audit source mismatch")
        expected = [SDK + "/bin/lean", "-DwarningAsError=true", "-R", prefix + "proof/base", PurePosixPath(source_path).name]
        output = self.old_command(archive, command, prefix, module, "axioms", expected)
        reports = axiom_reports(output, names)
        need(reports == command["named_axioms"], "Original axiom receipt differs from raw output")
        return reports

    def authenticate_original(self, binding):
        a, m = self.a, self.m
        shard = binding["shard"]
        zip_path = f"original-artifacts/shard-{shard}.zip"
        a.check(zip_path, {"sha256": binding["sha256"], "bytes": binding["expected_bytes"]})
        api_path = f"repos/{REPOSITORY}/actions/artifacts/{binding['artifact_id']}"
        metadata = loads(self.current_command(self.cs[f"artifact-{shard}-metadata"], f"artifact-{shard}-metadata", ["gh", "api", "--hostname", "github.com", api_path], STAGE, 120))
        actual_api = self.old_api[binding["artifact_id"]]
        for key in ("id", "name", "size_in_bytes", "digest", "expired", "workflow_run"):
            need(metadata[key] == actual_api[key], "Hosted vs independent original artifact metadata mismatch")
        self.current_command(self.cs[f"artifact-{shard}-download"], f"artifact-{shard}-download", ["gh", "api", "--hostname", "github.com", api_path + "/zip"], STAGE, 180)
        plan, report, batches = self.hist["plan"], self.hist["authenticated"], self.hist["batches"]
        old_report = next(x for x in report["shards"] if x["shard"] == shard)
        need(old_report["zip"] == binding, "Historical authenticator ZIP binding mismatch")
        prefix = HOST_ROOT + f"/hosted-results/shard-{shard}/"
        with zipfile.ZipFile(io.BytesIO(a.data(zip_path))) as nested_zip:
            n = Archive(nested_zip, "original-shard-" + str(shard))
            need(len(n.members) == binding["file_count"] and sum(x.file_size for x in n.members.values()) == binding["expanded_bytes"], "Original archive member/expanded count mismatch")
            inventory = n.json("wrapper-files.json")["files"]
            need(set(n.members) == set(inventory) | {"wrapper-files.json", "SHA256SUMS"}, "Original wrapper inventory incomplete")
            for relative, ref in inventory.items():
                need(ref["path"] == prefix + relative, "Original inventory absolute path mismatch")
                n.check(relative, ref)
            sums = {}
            for line in n.text("SHA256SUMS").splitlines():
                digest, relative = line.split(maxsplit=1)
                relative = relative.removeprefix("*").removeprefix("./")
                need(relative not in sums and re.fullmatch(r"[0-9a-f]{64}", digest), "Duplicate/invalid SHA256SUMS entry")
                sums[relative] = digest
                n.check(relative, {"sha256": digest})
            need(set(sums) == set(n.members) - {"SHA256SUMS"}, "Original SHA256SUMS coverage incomplete")
            start, end = n.json("shard-start.json"), n.json("shard-complete.json")
            n.check("shard-complete.json", old_report["complete_receipt"])
            need(start["source_commit"] == end["source_commit"] == ORIGINAL_SOURCE
                 and start["event_sha"] == end["event_sha"] == ORIGINAL_EVENT
                 and start["shard"] == end["shard"] == shard and end["status"] == "PASS", "Original shard completion/source mismatch")
            need(start["toolchain"] == plan["toolchain"] == m["toolchain"], "Cross-generation runtime pins disagree")
            for key in ("official_checker_run", "registered_problem_solved"):
                need(start[key] is False and end[key] is False, "Original scope marker changed")
            for key in ("modules", "indices", "references"):
                need(end[key] == plan["shards"][shard][key], "Original shard partition changed")
            common = {x["module"]: x for x in plan["base_modules"]}
            residual = {x["name"]: x for x in plan["residual_modules"]}
            need(end["base_modules"] == list(common), "Common55 ordered source inventory changed")
            for key, filename, historical_key in (("plan", "plan.json", "plan"), ("wrapper", "run-shard.py", "wrapper"), ("driver", "verify.py", "legacy_driver")):
                path = "proof/inputs/" + filename
                n.check(path, start[key])
                need(n.data(path) == self.hist_bytes[historical_key], "Original pinned driver/plan byte mismatch")
            n.check("proof/inputs/batches.json", plan["batch_manifest"])
            need(n.json("proof/inputs/batches.json") == batches, "Original batch data changed")
            need(set(start["setup_files"]) == set(m["toolchain"]["workflow_setup_files"]), "Original setup inventory mismatch")
            for ref in start["setup_files"].values():
                n.check(self.old_path(ref, prefix), ref)
            need(n.text("lean-version.txt").strip() == m["toolchain"]["version"], "Original compiler version mismatch")
            need(n.text("toolchain-archive-check.log") == "/home/runner/work/_temp/lean-4.33.1-linux.tar.zst: OK\n", "Original official archive check mismatch")
            for name in ("lean", "leanchecker"):
                need(start["installed_binaries"][name]["path"] == SDK + "/bin/" + name
                     and start["installed_binaries"][name]["sha256"] == m["toolchain"][name + "_binary_sha256"]
                     and start["installed_binaries"][name]["bytes"] == self.r["runtime_binaries"][name]["bytes"], "Original installed runtime identity mismatch")
            need(n.data("native-binaries.sha256") == a.data("setup/native-binaries.sha256"), "Original vs assembly binary hashes disagree")
            need(self.old_path(end["start_receipt"], prefix) == "shard-start.json", "Original start-receipt alias changed")
            n.check("shard-start.json", end["start_receipt"])
            need(set(end["module_receipts"]) == set(common) | set(end["modules"]), "Original module receipt coverage mismatch")
            recovered = {}
            consumed_command_receipts = {"proof/evidence/commands/E107MaskCutA639.axioms.json"}
            expected_objects = set()
            for name, ref in end["module_receipts"].items():
                receipt_path = self.old_path(ref, prefix)
                need(receipt_path == "proof/evidence/modules/" + name + ".json", "Original module receipt path changed")
                receipt_id = n.check(receipt_path, ref)
                receipt = n.json(receipt_path)
                need(receipt["status"] == "PASS" and receipt["module"] == name, "Original module failed")
                source_path = "proof/base/" + name + ".lean"
                expected = common.get(name, residual.get(name))
                need(expected is not None and receipt["source"]["source_commit"] == ORIGINAL_SOURCE, "Unbound original module/source ref")
                for pin in (expected, receipt["source"], self.rows[name]):
                    n.check(source_path, pin)
                need(n.data(source_path) == a.data("sources/" + self.rows[name]["stage_path"]), "Original/current source bytes disagree")
                phases = ["compile", "kernel"] + ([] if name in common else ["axioms"])
                need([c["phase"] for c in receipt["commands"]] == phases, "Original module phase coverage changed")
                compile_argv = [SDK + "/bin/lean", "-DwarningAsError=true", "-R", prefix + "proof/base", "-o", name + ".olean", name + ".lean"]
                kernel_argv = [SDK + "/bin/leanchecker", "-v", name]
                inline = inline_reports(self.old_command(n, receipt["commands"][0], prefix, name, "compile", compile_argv), self.rows[name]["inline_audits"])
                kernel = self.old_command(n, receipt["commands"][1], prefix, name, "kernel", kernel_argv)
                need(kernel == ("replaying " + name + "\n").encode(), "Original kernel target/output changed")
                named = self.old_axioms(n, receipt["commands"][2], prefix, name, [name + ".refuted"]) if name not in common else {}
                consumed_command_receipts |= {f"proof/evidence/commands/{name}.{phase}.json" for phase in phases}
                object_path = self.old_path(receipt["object"], prefix)
                need(object_path == "proof/base/" + name + ".olean", "Original object path changed")
                object_id = n.check(object_path, receipt["object"])
                companions = {}
                for suffix in SUFFIXES:
                    path = "proof/base/" + name + suffix
                    if path in n.members:
                        companions[suffix] = n.ident(path)
                        expected_objects.add(path)
                need(companions.get(".olean") == object_id, "Original object companion mismatch")
                if name in common:
                    need(object_id["sha256"] == report["common_objects"][name][str(shard)], "Common object hash differs from prior authenticated receipt")
                else:
                    prior = next(x for x in old_report["modules"] if x["module"] == name)
                    n.check(source_path, prior["source"])
                    n.check(object_path, prior["object"])
                    n.check(receipt_path, prior["receipt"])
                recovered[name] = {"source": n.ident(source_path), "companions": companions, "original_receipt": receipt_id}
                self.nested_modules.append({"shard": shard, "module": name, **recovered[name], "inline_axioms": inline, "named_axioms": named})
            need({x for x in n.members if x.startswith("proof/evidence/commands/")} == consumed_command_receipts, "Actual original command receipt inventory changed")
            need({x for x in n.members if x.endswith(SUFFIXES)} == expected_objects, "Actual original object sidecar inventory changed")
            base_ref = end["base_axiom_receipt"]
            base_path = self.old_path(base_ref, prefix)
            n.check(base_path, base_ref)
            base_reports = self.old_axioms(n, n.json(base_path), prefix, "E107MaskCutA639", m["original_base_axiom_names"])
            self.nested_audits.append({"shard": shard, "base_named_axioms": base_reports})
            expected_summary = {"shard": shard, "status": "AUTHENTICATED", "module_count": len(recovered), "files_authenticated": len(inventory), "complete_receipt": n.ident("shard-complete.json")}
            need(self.r["artifacts"][shard] == expected_summary, "Hosted original authentication summary mismatch")
            self.nested_inventories[str(shard)] = {"zip_identity": a.ident(zip_path), "members": n.all_ids(), "summary": expected_summary}
            return recovered

    def originals(self):
        m, plan, report = self.m, self.hist["plan"], self.hist["authenticated"]
        need(plan["source_commit"] == report["source_commit"] == ORIGINAL_SOURCE
             and report["event_sha"] == ORIGINAL_EVENT and report["status"] == "PASS"
             and report["common_objects_identical_across_all_eight_shards"] is True, "Historical lineage report mismatch")
        need(len(plan["base_modules"]) == 55 and set(plan["allowed_axioms"]) == ALLOWED
             and plan["official_checker_run"] is False and plan["registered_problem_solved"] is False, "Original plan scope/coverage changed")
        need([x["shard"] for x in m["artifacts"]] == list(range(8)) and len(self.r["artifacts"]) == 8, "Eight-shard order mismatch")
        recovered = [self.authenticate_original(binding) for binding in m["artifacts"]]
        common = [x["module"] for x in plan["base_modules"]]
        merged = {}
        for name in common:
            entries = [x[name] for x in recovered]
            need(all(x["source"] == entries[0]["source"] and x["companions"] == entries[0]["companions"] for x in entries), "Common source/object companions differ across original eight shards")
            merged[name] = entries[0]
        for shard in recovered:
            for name, record in shard.items():
                if name in common:
                    continue
                need(name not in merged, "Duplicated residual module across original shards")
                merged[name] = record
        need(set(merged) == set(m["reuse_modules"]) and len(merged) == 91
             and self.r["reused_objects"] == merged
             and self.r["common55_all_eight_identities_agree"] is True, "Reused91 exact byte lineage mismatch")
        need(self.original_command_counts == {"compile": 476, "kernel": 476, "axioms": 44}, "Original native command coverage mismatch")
        self.reused = merged

    def fresh(self):
        a, m, r = self.a, self.m, self.r
        need(r["kernel_targets"] == m["compile_order"] and set(r["fresh_objects"]) == set(m["compile_order"])
             and set(r["inline_axioms"]) == set(m["compile_order"]), "Fresh53 command/object coverage incomplete")
        fresh_members = set()
        for name in m["compile_order"]:
            row = self.rows[name]
            flags = FLAGS + (NEW_FLAGS if row["origin"] == "evidence" else [])
            relative = str(PurePosixPath(row["stage_path"]).with_suffix(".olean"))
            output = self.current_command(self.cs["compile-" + name], "compile-" + name, [SDK + "/bin/lean", *flags, "-R", STAGE, "-o", relative, row["stage_path"]], STAGE, 1200, True)
            need(inline_reports(output, row["inline_audits"]) == r["inline_axioms"][name], "Fresh inline axiom receipt differs from raw output")
            kernel = self.current_command(self.cs["kernel-" + name], "kernel-" + name, [SDK + "/bin/leanchecker", "-v", name], STAGE, 1200, True)
            need(kernel == ("replaying " + name + "\n").encode(), "Fresh kernel raw target mismatch")
            actual = {suffix: "fresh-objects/" + row["stage_path"][:-5] + suffix for suffix in SUFFIXES
                      if "fresh-objects/" + row["stage_path"][:-5] + suffix in a.members}
            need(set(actual) == set(r["fresh_objects"][name]) and ".olean" in actual, "Fresh object actual companion inventory mismatch")
            for suffix, path in actual.items():
                pin = r["fresh_objects"][name][suffix]
                need(pin["path"] == path, "Fresh object archive path mismatch")
                a.check(path, pin)
                fresh_members.add(path)
        need({x for x in a.members if x.startswith("fresh-objects/")} == fresh_members, "Unlisted fresh native object")
        audit_source = "import Signatures7759\n\n" + "".join("#print axioms " + name + "\n" for name in EXPECTED_NAMES)
        need(a.text("sources/Audit7759.lean") == audit_source, "Exact six-name audit source changed")
        output = self.current_command(self.cs["new-named-axioms"], "new-named-axioms", [SDK + "/bin/lean", *FLAGS, *NEW_FLAGS, "-R", STAGE, "Audit7759.lean"], STAGE, 120, True)
        reports = axiom_reports(output, EXPECTED_NAMES)
        need(reports == r["axioms"], "Final recursive named axiom report changed")
        self.final_axioms = reports

    def contracts(self):
        """Deterministic finite-list/type checks supplement the native evidence."""
        coverage = self.a.text("sources/lemmas/E107SemanticAssembly3823/ComplementCoverage.lean")
        lists = {}
        for name in ("copyIndices", "maskIndices", "supportIndices", "priorIndices", "remainingIndices"):
            matches = re.findall(r"def " + name + r" : List Nat := \[([^\]]*)\]", coverage, re.S)
            need(len(matches) == 1 and re.fullmatch(r"[\s\d,]*", matches[0]), "Coverage literal list parse failed")
            lists[name] = [int(x.strip()) for x in matches[0].split(",") if x.strip()]
        prior, remaining = lists["priorIndices"], lists["remainingIndices"]
        need(len(prior) == len(set(prior)) == 182 and len(remaining) == len(set(remaining)) == 808
             and set(prior).isdisjoint(remaining) and set(prior) | set(remaining) == set(range(990))
             and remaining == [x for x in range(990) if x not in set(prior)], "Literal182+808 partition changed")
        need(len(lists["copyIndices"]) == 33 and len(lists["maskIndices"]) == 5 and len(lists["supportIndices"]) == 146
             and set(prior) == set(lists["copyIndices"]) | {373} | set(lists["maskIndices"]) | set(lists["supportIndices"]), "Prior-component union mismatch")
        batches = self.hist["batches"]["batches"]
        batch_names = [f"E107SupportBatchA639{i:02d}" for i in range(38)]
        need([b["name"] for b in batches] == batch_names and self.hist["batches"]["prior"] == prior
             and [i for batch in batches for i in batch["indices"]] == remaining, "Original38-batch partition does not equal exact remaining808")
        residual = self.a.text("sources/lemmas/E107SemanticAssembly7759/Residual808.lean")
        need(re.findall(r"\b(E107SupportBatchA639\d\d)\.refuted\b", residual) == batch_names, "Residual assembly omits/reorders original batch contract")
        for batch in batches:
            self.a.check("sources/" + self.rows[batch["name"]]["stage_path"], batch)
        signatures = self.a.text("sources/Signatures7759.lean")
        literal = self.a.text("sources/lemmas/E107SemanticAssembly3823/SemanticRegisteredH2.lean")
        signature_body = signatures.split("theorem exact_literal_H2 :\n", 1)[1].split(" :=\n  E107SemanticAssembly7759.literal_registered_H2", 1)[0]
        definition_body = literal.split("def H2 : Prop :=\n", 1)[1].split("\nend OMA.", 1)[0]
        need(re.sub(r"\s+", "", signature_body) == re.sub(r"\s+", "", definition_body), "Complete literal H2 contract changed")
        peer = read_json(self.root / "peer-contract-review.json")
        need(peer["public_contracts"] == EXPECTED_NAMES and peer["source_edits"] is False and peer["remote_writes"] is False
             and peer["boundary"]["genuine_canonical_import_claimed"] is False, "Independent source review scope changed")
        for row in peer["sources"]:
            self.a.check("sources/" + self.rows[row["module"]]["stage_path"], row)
        self.partition = {"prior": 182, "remaining": 808, "union": 990, "both_nodup": True,
                          "disjoint": True, "ordered_complement_exact": True,
                          "original_batches": 38, "original_batch_lengths": [len(b["indices"]) for b in batches],
                          "remaining_exact_original_batch_concatenation": True,
                          "literal_H2_full_type_matches_local_parent": True,
                          "peer_source_review": file_id(self.root / "peer-contract-review.json")}

    def finish(self):
        need(len(self.command_inventory) == 1124, "Complete native/Git/API command count mismatch")
        outer_ids = self.a.all_ids()
        full = {"outer_zip": self.zip_identity, "outer_members": outer_ids,
                "original_shards": self.nested_inventories,
                "source_manifest": self.m["modules"], "reused_objects": self.reused,
                "fresh_objects": self.r["fresh_objects"], "commands": self.command_inventory,
                "original_module_receipts": self.nested_modules,
                "original_base_axioms": self.nested_audits, "final_axioms": self.final_axioms,
                "literal_contract_partition": self.partition,
                "external_workflow_supplements": {path: identity(data) for path, data in self.a.supplements.items()}}
        self.output.mkdir(parents=True, exist_ok=True)
        full_bytes = (json.dumps(full, sort_keys=True, separators=(",", ":")) + "\n").encode()
        inventory_path = self.output / "full-inventory.json.gz"
        inventory_path.write_bytes(gzip.compress(full_bytes, compresslevel=9, mtime=0))
        report = {
            "schema": "e107-l8f5-independent-assembly-receipt-v1", "session": SESSION,
            "status": "AUTHENTICATED_INIT_ONLY_ASSEMBLY", "auditor": file_id(Path(__file__)),
            "observed_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "provenance_bound": True, "api_files": {key: file_id(self.root / "api" / (key + ".json")) for key in self.api},
            "run": RUN, "run_attempt": 1, "head": HEAD, "job": JOB, "workflow": WORKFLOW,
            "artifact_id": ARTIFACT, "artifact": self.zip_identity,
            "historical_base": HISTORICAL, "original_run": ORIGINAL_RUN,
            "original_event": ORIGINAL_EVENT, "original_source": ORIGINAL_SOURCE,
            "counts": {"outer_members": len(outer_ids), "outer_expanded_bytes": sum(x["bytes"] for x in outer_ids.values()),
                       "original_zips": 8, "original_members": sum(len(x["members"]) for x in self.nested_inventories.values()),
                       "bound_source_modules": 144, "reused_modules": 91, "fresh_compiler_commands": 53,
                       "fresh_kernel_commands": 53, "fresh_named_axiom_reports": 6,
                       "original_module_receipts": len(self.nested_modules),
                       "original_native_commands": self.original_command_counts,
                       "assembly_commands": 128, "all_checked_command_receipts": len(self.command_inventory)},
            "runtime": self.m["toolchain"], "hosted_binary_measurements": self.r["runtime_binaries"],
            "compiler_flags": FLAGS, "new_source_flags": NEW_FLAGS,
            "original_compiler_flags": ["-DwarningAsError=true"],
            "fresh_timeout_seconds": 1200, "original_timeout_seconds": 1800,
            "named_axioms": self.final_axioms, "all_axiom_reports_within_standard_whitelist": True,
            "literal_contract_partition": self.partition,
            "common55_sources_and_object_companions_identical_across_eight_shards": True,
            "sources_exact_git_blobs_and_sha256": True,
            "archive_manifest_complete_without_supplements": False,
            "workflow_supplements": {path: {"origin": "separately retrieved immutable Git source, absent from original ZIP", "repository": REPOSITORY, "commit": ref, "repository_path": remote, "identity": file_id(self.root / "inputs" / local)}
                                     for path, (local, ref, remote) in SUPPLEMENTS.items()},
            "actual_object_sidecar_inventories_exact": True,
            "no_source_admissions_custom_axiom_or_native_decide_tokens": True,
            "full_inventory_gzip": file_id(inventory_path), "full_inventory_uncompressed": identity(full_bytes),
            "stock_verdict": None, "canonical_parent_imported": False,
            "registered_target_accepted": False, "root_problem_proved": False,
            "fresh_all_imports_replayed": False, "local_lean_execution": False,
            "scope": "Authenticated unchanged Init-only research assembly of all990 finite cases and the local literal H2. Genuine canonical Mathlib constants, official stock acceptance, registered-target acceptance, root proof and publication are not established by this artifact.",
            "trust_boundary": "Separately fetched GitHub API metadata binds exact hosted run/head/job and ZIP digest. All archived source, object and log bytes are independently rehashed locally. Runtime binary and source-checkout measurements come from the pinned API-bound hosted driver; the hosted SDK itself is not copied into the artifact or re-executed here.",
        }
        (self.output / "audit.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        return report

    def run(self):
        self.api_binding()
        with zipfile.ZipFile(self.zip_path) as z:
            supplements = {path: (self.root / "inputs" / local).read_bytes() for path, (local, _ref, _remote) in SUPPLEMENTS.items()}
            self.outer_inventory(Archive(z, "assembly", supplements))
            self.source_runtime_commands()
            self.originals()
            self.fresh()
            self.contracts()
            return self.finish()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--zip", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    zip_path = args.zip or args.root / "e107-assembly-48904753366-attempt1.zip"
    output = args.output or args.root / "authenticated"
    try:
        report = Audit(args.root, zip_path, output).run()
    except BaseException:
        output.mkdir(parents=True, exist_ok=True)
        (output / "audit-failure.log").write_text(traceback.format_exc())
        raise
    print(json.dumps({key: report[key] for key in ("status", "provenance_bound", "counts", "stock_verdict", "canonical_parent_imported")}, sort_keys=True))


if __name__ == "__main__":
    main()
