#!/usr/bin/env python3
"""Authenticate eight original E107 shards, then build only the missing assembly.

This is an Init-only research assembly gate. It never reports stock acceptance,
never modifies historical sources, and never substitutes axioms for imports.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import stat
import subprocess
import sys
import time
import traceback
import zipfile

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
OBJECT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir")
AXIOM_RE = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", re.S)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def identity(data: bytes) -> dict:
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def checked(path: Path, expected: dict) -> dict:
    require(path.is_file() and not path.is_symlink(), "Missing/nonregular input: " + str(path))
    result = identity(path.read_bytes())
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(result[key] == expected[key], f"Changed {key}: {path}")
    return result


def safe_relative(value: str) -> Path:
    p = PurePosixPath(value)
    require(bool(value) and not p.is_absolute() and ".." not in p.parts and "\\" not in value,
            "Unsafe relative path: " + value)
    return Path(*p.parts)


def unique_pairs(pairs: list) -> dict:
    answer = {}
    for key, value in pairs:
        require(key not in answer, "Duplicate JSON key: " + key)
        answer[key] = value
    return answer


def read_json(path: Path) -> dict:
    return json.loads(path.read_text(), object_pairs_hook=unique_pairs)


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def parse_axioms(output: str, expected: list[str] | None = None) -> dict[str, list[str]]:
    """Accept only complete, unique, standard-only reports, including wrapping."""
    found, position = {}, 0
    for match in AXIOM_RE.finditer(output):
        require(not output[position:match.start()].strip(), "Unparsed axiom audit output")
        name = match[1]
        require(name not in found, "Duplicate axiom report: " + name)
        axioms = [x.strip() for x in match[2].split(",")] if match[2] else []
        require(len(axioms) == len(set(axioms)) and not set(axioms) - ALLOWED,
                "Unexpected or duplicate axiom in " + name)
        found[name] = axioms
        position = match.end()
    require(not output[position:].strip(), "Unparsed trailing axiom audit output")
    if expected is not None:
        require(list(found) == expected, "Missing, additional or reordered axiom report")
    return found


def inline_audits(source: str) -> list[str]:
    return re.findall(r"^#print\s+axioms\s+(\S+)\s*$", source, re.M)


def check_inline(output: str, references: list[str]) -> dict:
    found = parse_axioms(output)
    require(len(found) == len(references), "Inline axiom report count changed")
    for actual, reference in zip(found, references):
        require(actual == reference or actual.endswith("." + reference),
                "Inline report does not resolve its source name: " + reference)
    return found


class Gate:
    def __init__(self, args: argparse.Namespace):
        self.args = args
        self.manifest = read_json(args.manifest)
        self.evidence = args.evidence.resolve(strict=True)
        self.historical = args.historical.resolve(strict=True)
        self.sdk = args.sdk.resolve(strict=True)
        self.results = args.results.resolve()
        self.stage = args.stage.resolve()
        require(not self.stage.exists(), "A fresh nonexistent stage directory is required")
        require(not (self.results / "receipt.json").exists(), "Do not overwrite an earlier attempt")
        self.results.mkdir(parents=True, exist_ok=True)
        self.stage.mkdir(parents=True)
        self.receipt = {"schema": "e107-7759-authenticated-assembly-v1", "session": self.manifest["session"],
                        "started_utc": now(), "status": "RUNNING", "stock_verdict": None,
                        "scope": self.manifest["scope"], "canonical_parent_imported": False,
                        "fresh_all_imports_replayed": False, "commands": [], "sources": {},
                        "reused_objects": {}, "fresh_objects": {}, "artifacts": [], "axioms": {}}
        self.rows = {row["module"]: row for row in self.manifest["modules"]}
        require(len(self.rows) == len(self.manifest["modules"]), "Duplicate module name")
        self.native_env = dict(os.environ)
        for name in ("LEAN_SYSROOT", "LEAN_OPTS", "ELAN_TOOLCHAIN", "GH_TOKEN", "GITHUB_TOKEN"):
            self.native_env.pop(name, None)
        self.native_env.update(PATH=str(self.sdk / "bin") + os.pathsep + os.environ.get("PATH", ""),
                               LEAN_PATH=str(self.stage), LEAN_SRC_PATH=str(self.stage), LEAN_NUM_THREADS="1")
        self.save()

    def save(self) -> None:
        write_json(self.results / "receipt.json", self.receipt)

    def preserve(self, source: Path, relative: str) -> dict:
        destination = self.results / safe_relative(relative)
        destination.parent.mkdir(parents=True, exist_ok=True)
        if source.resolve() != destination.resolve():
            shutil.copyfile(source, destination)
        return {"path": relative, **identity(destination.read_bytes())}

    def command(self, label: str, argv: list[str], *, cwd: Path | None = None,
                env: dict | None = None, timeout: int = 900, stdout_file: Path | None = None) -> bytes:
        require(re.fullmatch(r"[A-Za-z0-9_.-]+", label) is not None, "Unsafe command label")
        out = stdout_file or self.results / "commands" / (label + ".stdout")
        err = self.results / "commands" / (label + ".stderr")
        usage = self.results / "commands" / (label + ".resources.json")
        for p in (out, err, usage):
            p.parent.mkdir(parents=True, exist_ok=True)
        row = {"label": label, "argv": argv, "cwd": str(cwd or self.stage), "started_utc": now(),
               "timeout_seconds": timeout, "exit_code": None,
               "stdout": out.relative_to(self.results).as_posix(),
               "stderr": err.relative_to(self.results).as_posix()}
        if env is self.native_env:
            row["native_environment"] = {k: env[k] for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_NUM_THREADS")}
        self.receipt["commands"].append(row)
        self.save()
        print(json.dumps({"command": label, "argv": argv}), flush=True)
        started = time.monotonic()
        proc = None
        try:
            with out.open("wb") as stdout, err.open("wb") as stderr:
                proc = subprocess.Popen(argv, cwd=cwd or self.stage, env=env, stdout=stdout,
                                        stderr=stderr, start_new_session=True)
                killed = None
                while True:
                    ended, status, resources = os.wait4(proc.pid, os.WNOHANG)
                    if ended:
                        proc.returncode = os.waitstatus_to_exitcode(status)
                        row["exit_code"] = proc.returncode
                        write_json(usage, {"observer": "os.wait4 direct child", "user_seconds": resources.ru_utime,
                                          "system_seconds": resources.ru_stime, "max_rss_kib": resources.ru_maxrss})
                        row["max_rss_kib"] = resources.ru_maxrss
                        break
                    if time.monotonic() - started > timeout and killed is None:
                        row["timed_out"] = True
                        killed = time.monotonic()
                        os.killpg(proc.pid, signal.SIGTERM)
                    elif killed is not None and time.monotonic() - killed > 5:
                        os.killpg(proc.pid, signal.SIGKILL)
                    time.sleep(0.05)
        finally:
            if proc is not None and proc.returncode is None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait(timeout=10)
                except (ProcessLookupError, subprocess.TimeoutExpired):
                    pass
            row["elapsed_seconds"] = round(time.monotonic() - started, 6)
            row["finished_utc"] = now()
            for key, path in (("stdout", out), ("stderr", err), ("resources", usage)):
                if path.exists():
                    row[key + "_identity"] = {"path": path.relative_to(self.results).as_posix(), **identity(path.read_bytes())}
            self.save()
        require(row["exit_code"] == 0 and not row.get("timed_out"), "Command failed: " + label)
        return out.read_bytes()

    def authenticate_sources(self) -> dict:
        m = self.manifest
        evidence_head = self.command("evidence-head", ["git", "rev-parse", "HEAD"], cwd=self.evidence, timeout=60).decode().strip()
        if os.environ.get("GITHUB_SHA"):
            require(evidence_head == os.environ["GITHUB_SHA"], "Evidence is not exact GITHUB_SHA")
        historical_head = self.command("historical-head", ["git", "rev-parse", "HEAD"], cwd=self.historical, timeout=60).decode().strip()
        require(historical_head == m["immutable_base"], "Historical checkout is not the claimed immutable base")
        self.receipt.update(evidence_commit=evidence_head, historical_commit=historical_head)
        historical_paths = [x["path"] for x in m["historical_inputs"]]
        historical_paths += [x["path"] for x in self.rows.values() if x["origin"] == "historical"]
        evidence_paths = [x["path"] for x in self.rows.values() if x["origin"] == "evidence"]
        evidence_paths += m["harness_paths"] + [m["workflow_path"]]
        trees = {}
        for label, repo, paths in (("historical", self.historical, historical_paths), ("evidence", self.evidence, evidence_paths)):
            data = self.command(label + "-tree", ["git", "ls-tree", "-rz", "HEAD", "--", *sorted(set(paths))], cwd=repo, timeout=60)
            records = {}
            for item in data.split(b"\0"):
                if not item:
                    continue
                meta, path = item.split(b"\t", 1)
                mode, kind, blob = meta.decode().split()
                require(kind == "blob" and mode in ("100644", "100755"), "Nonregular Git input")
                records[path.decode()] = blob
            require(set(records) == set(paths), label + " committed input paths are incomplete")
            trees[label] = records
        self.receipt["harness"] = {}
        for path in m["harness_paths"] + [m["workflow_path"]]:
            source = self.evidence / safe_relative(path)
            checked(source, {"git_blob": trees["evidence"][path]})
            self.receipt["harness"][path] = self.preserve(source, "inputs/harness/" + path)
        require((self.evidence / m["workflow_path"]).read_bytes() == (HERE / "workflow.yml").read_bytes(),
                "Published workflow differs from frozen harness copy")
        require(Path(__file__).resolve() == (self.evidence / m["driver_path"]).resolve(), "Unexpected running driver")
        require(self.args.manifest.resolve() == (self.evidence / m["manifest_path"]).resolve(), "Unexpected manifest path")
        checked(self.evidence / safe_relative(m["inventory_provenance"]["path"]),
                m["inventory_provenance"]["identity"])
        inputs = {}
        for binding in m["historical_inputs"]:
            path = binding["path"]
            source = self.historical / safe_relative(path)
            checked(source, {**binding, "git_blob": trees["historical"][path]})
            require(trees["historical"][path] == binding["git_blob"], "Historical input tree binding changed")
            self.preserve(source, "inputs/historical/" + path)
            inputs[binding["key"]] = read_json(source) if path.endswith(".json") else source.read_bytes()
        known = set(self.rows)
        for name, row in self.rows.items():
            repo = self.historical if row["origin"] == "historical" else self.evidence
            source = repo / safe_relative(row["path"])
            info = checked(source, row)
            require(info["git_blob"] == trees[row["origin"]][row["path"]], "Source differs from committed tree")
            text = source.read_text()
            imports = re.findall(r"^(?:public\s+)?import\s+([^\n]+)$", text, re.M)
            require(imports == row["imports"], "Source imports changed: " + name)
            require(all(x in known or x == "Init" or x.startswith("Init.") for x in imports), "Import outside authenticated Init closure")
            require(inline_audits(text) == row["inline_audits"], "Inline audit source changed: " + name)
            if row["origin"] == "evidence":
                declarations = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text, re.M)
                require(declarations == [x.rsplit(".", 1)[-1] for x in row["public_theorems"]], "New public theorem inventory changed")
            destination = self.stage / safe_relative(row["stage_path"])
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
            self.receipt["sources"][name] = {"repository_path": row["path"], "origin": row["origin"],
                                                "staged_path": row["stage_path"], **info}
            self.preserve(source, "sources/" + row["stage_path"])
        self.save()
        return inputs

    def authenticate_runtime(self, toolchain: dict) -> None:
        for name in ("lean", "leanchecker"):
            info = checked(self.sdk / "bin" / name, {"sha256": toolchain[name + "_binary_sha256"]})
            self.receipt.setdefault("runtime_binaries", {})[name] = info
        version = self.command("lean-version", [str(self.sdk / "bin/lean"), "--version"], env=self.native_env, timeout=60).decode().strip()
        require(version == toolchain["version"], "Wrong Lean version")
        self.receipt["lean_version"] = version
        setup = self.results / "setup"
        require((setup / "toolchain-archive-check.log").exists(), "Missing workflow archive verification")
        require(re.fullmatch(r".*lean-4\.33\.1-linux\.tar\.zst: OK\s*", (setup / "toolchain-archive-check.log").read_text()) is not None,
                "Lean archive check did not pass")
        require((setup / "expected-archive-sha256.txt").read_text().strip() == toolchain["archive_sha256"], "Wrong workflow archive hash")
        self.receipt["setup_files"] = {p.name: identity(p.read_bytes()) for p in sorted(setup.iterdir()) if p.is_file()}
        self.save()

    def download_artifact(self, binding: dict) -> Path:
        artifact_id, shard = binding["artifact_id"], binding["shard"]
        prefix = f"repos/{self.manifest['artifact_repository']}/actions/artifacts/{artifact_id}"
        require(bool(os.environ.get("GH_TOKEN")), "GH_TOKEN with actions:read is required for artifact retrieval")
        # gh owns authentication and redirect handling. No bearer header is passed
        # to curl or copied to a storage URL, and no response headers are logged.
        metadata = self.command(f"artifact-{shard}-metadata", ["gh", "api", "--hostname", "github.com", prefix], timeout=120)
        info = json.loads(metadata)
        require(info["id"] == artifact_id and not info["expired"], "Wrong or expired original artifact")
        require(info["workflow_run"]["id"] == self.manifest["original_run"], "Artifact belongs to a different run")
        require(info["workflow_run"]["head_sha"] == self.manifest["original_event"], "Artifact event changed")
        archive = self.results / "original-artifacts" / f"shard-{shard}.zip"
        self.command(f"artifact-{shard}-download", ["gh", "api", "--hostname", "github.com", prefix + "/zip"],
                     timeout=180, stdout_file=archive)
        checked(archive, {"bytes": binding["expected_bytes"], "sha256": binding["sha256"]})
        return archive

    def extract_artifact(self, archive: Path, binding: dict) -> Path:
        destination = self.stage.parent / (self.stage.name + "-original-shards") / str(binding["shard"])
        require(not destination.exists(), "Original extraction directory already exists")
        destination.mkdir(parents=True)
        with zipfile.ZipFile(archive) as z:
            files = [x for x in z.infolist() if not x.is_dir()]
            require(len(files) == binding["file_count"], "Original archive member count changed")
            require(sum(x.file_size for x in files) == binding["expanded_bytes"], "Original archive expanded size changed")
            seen = set()
            for item in files:
                path = safe_relative(item.filename)
                require(path.as_posix() not in seen, "Duplicate archive member")
                seen.add(path.as_posix())
                mode = item.external_attr >> 16
                require(not stat.S_ISLNK(mode), "Archive symlink rejected")
                target = destination / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(z.read(item))
        require((destination / "wrapper-files.json").is_file(), "Original archive layout changed")
        return destination

    def authenticate_shard(self, directory: Path, shard_binding: dict, inputs: dict) -> dict:
        shard = shard_binding["shard"]
        plan, report, batches = inputs["plan"], inputs["authenticated"], inputs["batches"]
        expected_shard = plan["shards"][shard]
        pinned_report = next(x for x in report["shards"] if x["shard"] == shard)
        require(pinned_report["zip"] == shard_binding, "ZIP binding differs from authenticated report")
        prefix = f"/home/runner/work/math-work/math-work/hosted-results/shard-{shard}/"

        def resolve(record: dict) -> Path:
            require(record["path"].startswith(prefix), "Historical receipt path outside original shard")
            return directory / safe_relative(record["path"][len(prefix):])

        def checkrec(record: dict) -> dict:
            return checked(resolve(record), record)

        inventory = read_json(directory / "wrapper-files.json")
        for relative, record in inventory["files"].items():
            require(record["path"] == prefix + relative, "Historical inventory path mismatch")
            checked(directory / safe_relative(relative), record)
        actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()}
        require(actual == set(inventory["files"]) | {"wrapper-files.json", "SHA256SUMS"}, "Incomplete original file inventory")
        sums = {}
        for line in (directory / "SHA256SUMS").read_text().splitlines():
            digest, relative = line.split(maxsplit=1)
            relative = relative.removeprefix("*").removeprefix("./")
            require(relative not in sums, "Duplicate SHA256SUMS entry")
            sums[relative] = digest
            checked(directory / safe_relative(relative), {"sha256": digest})
        require(set(sums) == actual - {"SHA256SUMS"}, "Original SHA256SUMS coverage is incomplete")
        start, end = read_json(directory / "shard-start.json"), read_json(directory / "shard-complete.json")
        checked(directory / "shard-complete.json", pinned_report["complete_receipt"])
        require(start["source_commit"] == end["source_commit"] == self.manifest["original_source"], "Original source commit changed")
        require(start["event_sha"] == end["event_sha"] == self.manifest["original_event"], "Original event changed")
        require(start["shard"] == end["shard"] == shard and end["status"] == "PASS", "Original shard did not pass")
        for key in ("official_checker_run", "registered_problem_solved"):
            require(start[key] is False and end[key] is False, "Historical scope marker changed")
        for key in ("modules", "indices", "references"):
            require(end[key] == expected_shard[key], "Original shard assignment changed")
        common = {x["module"]: x for x in plan["base_modules"]}
        residual = {x["name"]: x for x in plan["residual_modules"]}
        require(end["base_modules"] == list(common), "Original common module order changed")
        require(start["toolchain"] == plan["toolchain"] == self.manifest["toolchain"], "Original toolchain metadata changed")
        for key, filename, expected in (("plan", "plan.json", inputs["plan_bytes"]),
                                         ("wrapper", "run-shard.py", inputs["wrapper"]),
                                         ("driver", "verify.py", inputs["legacy_driver"])):
            path = directory / "proof/inputs" / filename
            checked(path, start[key])
            require(path.read_bytes() == expected, "Original driver/plan bytes changed")
        checked(directory / "proof/inputs/batches.json", plan["batch_manifest"])
        require(read_json(directory / "proof/inputs/batches.json") == batches, "Original batch manifest changed")
        for record in start["setup_files"].values():
            checkrec(record)
        require(set(start["setup_files"]) == set(plan["toolchain"]["workflow_setup_files"]),
                "Historical setup evidence inventory changed")
        require((directory / "lean-version.txt").read_text().strip() == self.manifest["toolchain"]["version"], "Historical compiler version changed")
        require(re.fullmatch(r".*lean-4\.33\.1-linux\.tar\.zst: OK\s*", (directory / "toolchain-archive-check.log").read_text()) is not None,
                "Historical toolchain archive check failed")
        for name in ("lean", "leanchecker"):
            require(start["installed_binaries"][name]["sha256"] == self.manifest["toolchain"][name + "_binary_sha256"], "Historical runtime binary changed")
        binary_lines = (directory / "native-binaries.sha256").read_text().splitlines()
        require(len(binary_lines) == 2, "Historical binary hash log is incomplete")
        for line, name in zip(binary_lines, ("lean", "leanchecker")):
            digest, path = line.split(maxsplit=1)
            require(digest == self.manifest["toolchain"][name + "_binary_sha256"] and
                    path == start["installed_binaries"][name]["path"], "Historical binary hash log changed")
        checkrec(end["start_receipt"])

        def authenticate_command(command: dict) -> None:
            require(command["exit"] == 0 and not command.get("timed_out", False) and command["no_error_diagnostic"] is True,
                    "Original command did not pass")
            for field in ("stdout", "stderr", "resources"):
                checkrec(command[field])
            text = resolve(command["stdout"]).read_text() + resolve(command["stderr"]).read_text()
            require(re.search(r"(^|\n).*\b(?:error|warning):", text) is None, "Original error/warning diagnostic")

        def authenticate_axioms(command: dict, names: list[str], module: str) -> dict:
            authenticate_command(command)
            checkrec(command["audit_source"])
            expected_source = "import " + module + "\n\n" + "".join("#print axioms " + x + "\n" for x in names)
            require(resolve(command["audit_source"]).read_text() == expected_source, "Original audit source changed")
            require(command["command"] == [start["installed_binaries"]["lean"]["path"],
                    "-DwarningAsError=true", "-R", prefix + "proof/base", resolve(command["audit_source"]).name],
                    "Original audit command changed")
            require(command["cwd"] == prefix + "proof/base", "Original audit root changed")
            named = parse_axioms(resolve(command["stdout"]).read_text(), names)
            require(named == command["named_axioms"], "Original reported axiom list differs from raw output")
            return named

        require(set(end["module_receipts"]) == set(common) | set(end["modules"]), "Missing original module receipt")
        modules = {}
        for name, reference in end["module_receipts"].items():
            checkrec(reference)
            receipt = read_json(resolve(reference))
            require(receipt["status"] == "PASS" and receipt["module"] == name, "Original module receipt failed")
            expected = common.get(name, residual.get(name))
            require(expected is not None, "Unlisted original module")
            source = directory / "proof/base" / (name + ".lean")
            checked(source, expected)
            checked(source, receipt["source"])
            checked(source, self.rows[name])
            require(source.read_bytes() == (self.stage / self.rows[name]["stage_path"]).read_bytes(), "Archive and immutable-base source bytes differ")
            require(receipt["source"]["source_commit"] == self.manifest["original_source"], "Historical module source ref changed")
            phases = ["compile", "kernel"] + ([] if name in common else ["axioms"])
            require([x["phase"] for x in receipt["commands"]] == phases, "Original phase coverage changed")
            for command in receipt["commands"]:
                authenticate_command(command)
                require(read_json(directory / "proof/evidence/commands" / (name + "." + command["phase"] + ".json")) == command,
                        "Original duplicated command receipt differs")
            compile_command, kernel_command = receipt["commands"][:2]
            require(compile_command["command"] == [start["installed_binaries"]["lean"]["path"],
                    "-DwarningAsError=true", "-R", prefix + "proof/base", "-o", name + ".olean", name + ".lean"],
                    "Original compile command changed")
            require(kernel_command["command"] == [start["installed_binaries"]["leanchecker"]["path"], "-v", name],
                    "Original kernel replay command changed")
            require(compile_command["cwd"] == prefix + "proof/base" and kernel_command["cwd"] == prefix + "proof/base",
                    "Original command working root changed")
            require(compile_command["environment"]["LEAN_PATH"] == prefix + "proof/base" and
                    kernel_command["environment"]["LEAN_PATH"] == prefix + "proof/base", "Original Lean search root changed")
            check_inline(resolve(compile_command["stdout"]).read_text(), self.rows[name]["inline_audits"])
            require(resolve(kernel_command["stdout"]).read_text() == "replaying " + name + "\n",
                    "Original kernel raw output identifies a different replay")
            if name not in common:
                authenticate_axioms(receipt["commands"][-1], [name + ".refuted"], name)
            object_info = checkrec(receipt["object"])
            require(resolve(receipt["object"]) == directory / "proof/base" / (name + ".olean"), "Original object path changed")
            companions = {}
            for suffix in OBJECT_SUFFIXES:
                path = directory / "proof/base" / (name + suffix)
                if path.exists():
                    companions[suffix] = identity(path.read_bytes())
            require(companions.get(".olean") == object_info, "Original main object binding mismatch")
            if name in common:
                require(object_info["sha256"] == report["common_objects"][name][str(shard)], "Common object differs from prior authentication")
            else:
                old = next(x for x in pinned_report["modules"] if x["module"] == name)
                checked(source, old["source"])
                checked(resolve(receipt["object"]), old["object"])
                checked(resolve(reference), old["receipt"])
            modules[name] = {"directory": str(directory / "proof/base"), "companions": companions,
                             "source": identity(source.read_bytes()), "receipt": identity(resolve(reference).read_bytes())}
        checkrec(end["base_axiom_receipt"])
        base_audit = read_json(resolve(end["base_axiom_receipt"]))
        authenticate_axioms(base_audit, self.manifest["original_base_axiom_names"], "E107MaskCutA639")
        return {"shard": shard, "status": "AUTHENTICATED", "module_count": len(modules),
                "files_authenticated": len(inventory["files"]), "complete_receipt": identity((directory / "shard-complete.json").read_bytes()),
                "modules": modules}

    def reuse_originals(self, inputs: dict) -> None:
        plan, report = inputs["plan"], inputs["authenticated"]
        require(plan["source_commit"] == report["source_commit"] == self.manifest["original_source"], "Original plan/ref mismatch")
        require(report["status"] == "PASS" and report["event_sha"] == self.manifest["original_event"], "Original authentication did not pass")
        require(report["common_objects_identical_across_all_eight_shards"] is True, "Missing original common identity check")
        require(set(plan["allowed_axioms"]) == ALLOWED and len(plan["base_modules"]) == 55, "Original plan coverage changed")
        require(plan["official_checker_run"] is False and plan["registered_problem_solved"] is False, "Original plan scope changed")
        artifacts = []
        for binding in self.manifest["artifacts"]:
            archive = self.download_artifact(binding)
            directory = self.extract_artifact(archive, binding)
            authenticated = self.authenticate_shard(directory, binding, inputs)
            artifacts.append(authenticated)
            self.receipt["artifacts"].append({k: v for k, v in authenticated.items() if k != "modules"})
            self.save()
        require([x["shard"] for x in artifacts] == list(range(8)), "Exactly eight ordered shards are required")
        common = [x["module"] for x in plan["base_modules"]]
        reused = {}
        for name in common:
            entries = [x["modules"][name] for x in artifacts]
            require(all(x["source"] == entries[0]["source"] and x["companions"] == entries[0]["companions"] for x in entries),
                    "Shared source/object companions differ across eight artifacts: " + name)
            reused[name] = entries[0]
        for artifact in artifacts:
            for name, row in artifact["modules"].items():
                if name in common:
                    continue
                require(name not in reused, "Duplicate residual module between artifacts")
                reused[name] = row
        require(set(reused) == set(self.manifest["reuse_modules"]) and len(reused) == 91,
                "Expected common55 plus residual36 reuse set is incomplete")
        # No old proof object reaches the Lean search path until every shard and
        # every common companion identity has passed the preceding checks.
        for name, row in reused.items():
            for suffix, expected in row["companions"].items():
                source = Path(row["directory"]) / (name + suffix)
                checked(source, expected)
                target = self.stage / (name + suffix)
                require(not target.exists(), "Conflicting reused object: " + name)
                shutil.copyfile(source, target)
            self.receipt["reused_objects"][name] = {"companions": row["companions"], "source": row["source"],
                                                        "original_receipt": row["receipt"]}
        self.receipt["common55_all_eight_identities_agree"] = True
        self.save()

    def preserve_fresh_objects(self, name: str) -> None:
        relative = Path(self.rows[name]["stage_path"]).with_suffix("")
        objects = {}
        for suffix in OBJECT_SUFFIXES:
            path = self.stage / (relative.as_posix() + suffix)
            if path.exists():
                objects[suffix] = self.preserve(path, "fresh-objects/" + relative.as_posix() + suffix)
        if objects:
            self.receipt["fresh_objects"][name] = objects
            self.save()

    def compile_new_objects(self) -> None:
        compiled = set(self.manifest["reuse_modules"])
        for name in self.manifest["compile_order"]:
            row = self.rows[name]
            require(all(x in compiled or x == "Init" or x.startswith("Init.") for x in row["imports"]), "Build order omits an import")
            base = self.stage / Path(row["stage_path"]).with_suffix("")
            require(not any(Path(str(base) + suffix).exists() for suffix in OBJECT_SUFFIXES), "Fresh target already has an object")
            flags = list(self.manifest["compiler_flags"])
            if row["origin"] == "evidence":
                flags += self.manifest["new_source_flags"]
            relative_object = Path(row["stage_path"]).with_suffix(".olean").as_posix()
            try:
                output = self.command("compile-" + name, [str(self.sdk / "bin/lean"), *flags, "-R", str(self.stage),
                                       "-o", relative_object, row["stage_path"]], env=self.native_env,
                                      timeout=self.manifest["native_timeout_seconds"])
            finally:
                self.preserve_fresh_objects(name)
            require(not (self.results / "commands" / ("compile-" + name + ".stderr")).read_bytes(), "Compiler stderr is not empty")
            self.receipt.setdefault("inline_axioms", {})[name] = check_inline(output.decode(), row["inline_audits"])
            obj = self.stage / relative_object
            before = identity(obj.read_bytes())
            output = self.command("kernel-" + name, [str(self.sdk / "bin/leanchecker"), "-v", name],
                                  env=self.native_env, timeout=self.manifest["native_timeout_seconds"])
            require(identity(obj.read_bytes()) == before, "Fresh object changed during kernel replay")
            require(output.decode() == "replaying " + name + "\n", "Kernel raw output identifies a different target")
            require(not (self.results / "commands" / ("kernel-" + name + ".stderr")).read_bytes(), "Kernel stderr is not empty")
            self.receipt.setdefault("kernel_targets", []).append(name)
            compiled.add(name)
            self.save()
        require(compiled == set(self.rows), "Not every bound module is available after compilation")

    def final_audit(self) -> None:
        names = self.manifest["new_named_axioms"]
        require(len(names) == len(set(names)) == 6, "The complete new named audit must contain exactly six names")
        source = "import Signatures7759\n\n" + "".join("#print axioms " + name + "\n" for name in names)
        path = self.stage / "Audit7759.lean"
        path.write_text(source)
        self.preserve(path, "sources/Audit7759.lean")
        flags = self.manifest["compiler_flags"] + self.manifest["new_source_flags"]
        output = self.command("new-named-axioms", [str(self.sdk / "bin/lean"), *flags, "-R", str(self.stage), "Audit7759.lean"],
                              env=self.native_env, timeout=120)
        require(not (self.results / "commands/new-named-axioms.stderr").read_bytes(), "Axiom audit stderr is not empty")
        self.receipt["axioms"] = parse_axioms(output.decode(), names)
        for name, source in self.receipt["sources"].items():
            checked(self.stage / source["staged_path"], source)
        for name, row in self.receipt["reused_objects"].items():
            for suffix, expected in row["companions"].items():
                checked(self.stage / (name + suffix), expected)
        for name, objects in self.receipt["fresh_objects"].items():
            base = Path(self.rows[name]["stage_path"]).with_suffix("").as_posix()
            for suffix, expected in objects.items():
                checked(self.stage / (base + suffix), expected)
        require(self.receipt["kernel_targets"] == self.manifest["compile_order"], "Fresh kernel replay coverage incomplete")
        require(set(self.receipt["fresh_objects"]) == set(self.manifest["compile_order"]), "Fresh object archive incomplete")
        self.save()

    def execute(self) -> None:
        try:
            inputs = self.authenticate_sources()
            plan_path = self.historical / next(x["path"] for x in self.manifest["historical_inputs"] if x["key"] == "plan")
            inputs["plan_bytes"] = plan_path.read_bytes()
            self.authenticate_runtime(self.manifest["toolchain"])
            self.reuse_originals(inputs)
            self.compile_new_objects()
            self.final_audit()
            self.receipt["status"] = "PASS_AUTHENTICATED_INIT_ONLY_ASSEMBLY"
        except BaseException as error:
            self.receipt["status"] = "FAIL"
            self.receipt["error"] = type(error).__name__ + ": " + str(error)
            (self.results / "failure.traceback.txt").write_text(traceback.format_exc())
            raise
        finally:
            for name in self.manifest["compile_order"]:
                self.preserve_fresh_objects(name)
            self.receipt["finished_utc"] = now()
            self.save()
            files = {p.relative_to(self.results).as_posix(): identity(p.read_bytes())
                     for p in sorted(self.results.rglob("*")) if p.is_file() and p.name != "files.json"}
            write_json(self.results / "files.json", {"created_utc": now(), "files": files})
        print(json.dumps({"status": self.receipt["status"], "reused_modules": len(self.receipt["reused_objects"]),
                          "fresh_modules": len(self.receipt["fresh_objects"]), "new_named_axioms": len(self.receipt["axioms"]),
                          "stock_verdict": None, "canonical_parent_imported": False}), flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, default=Path("evidence"))
    parser.add_argument("--historical", type=Path, default=Path("historical"))
    parser.add_argument("--sdk", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, default=HERE / "inputs.json")
    parser.add_argument("--stage", type=Path, default=Path("stage-e107-7759"))
    parser.add_argument("--results", type=Path, default=Path("results/e107-assembly-7759"))
    args = parser.parse_args()
    signal.signal(signal.SIGTERM, lambda _signal, _frame: (_ for _ in ()).throw(KeyboardInterrupt("Runner termination")))
    Gate(args).execute()


if __name__ == "__main__":
    main()
