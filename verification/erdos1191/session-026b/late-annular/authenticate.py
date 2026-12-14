#!/usr/bin/env python3
"""Offline, independent authentication of the 026b native research gate.

No archive member is extracted or executed. Git is read only. A failed native
gate is preserved as a prefix, never promoted to acceptance. Metadata must be
the actual GitHub run/jobs/artifacts JSON and complete raw job.log supplied by
the caller. This authenticates evidence; it does not run Lean a second time.

python authenticate.py PACKET OUTPUT --repo REPOSITORY --commit COMMIT --run-id ID
PACKET contains artifact.zip, run.json, jobs.json, artifacts.json and job.log.
Use --preflight without PACKET to check only committed source/control bindings.
"""
import argparse
import datetime as dt
import hashlib
import json
import math
import re
import stat
import struct
import subprocess
import sys
import zipfile
from pathlib import Path, PurePosixPath

SESSION = "sess-20261214-0607-026b"
REL = "verification/erdos1191/session-026b/late-annular/"
WORKFLOW = ".github/workflows/e1191-late-annular-026b.yml"
MANIFEST_SHA = "505713819b2475f573a38e0eb87cd2b5e56258a2987c0df4f5e835ae9de505d1"
BASE = "f1741d46df71efeb21c63c00227de8857a11f7b3"
EXTENSION = "8a3f885989e74f8525662f542ab9b3f9f9acdadd"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    "EndpointTriangle", "DyadicMass", "EndpointScale", "lemmas.EndpointGapInvolution3727",
    "lemmas.AssignedHorizonWeightCCA8", "lemmas.AssignedProxyWeightCCA8",
    "LowAnnularWeightBridge0366", "W96WeightInput", "CodeEnergy", "UniformCounts",
    "AnnularUpperShell0366", "AnnularUpperMass0366", "ExpectedTypes", "LateForwardWindow",
    "ForwardExpectedTypes", "lemmas.ProxyShellBudgetC022", "lemmas.WeightedFiberCauchyC022",
    "lemmas.WeightedMixedDegreeC022", "lemmas.WeightedSidonBridgeC022",
    "lemmas.AssignedHorizonMassCCA8", "lemmas.WeightedSumsetLowerC022",
    "lemmas.AssignedHorizonConcentrationCCA8", "lemmas.WeightedSidonCollisionC022",
    "lemmas.CloseScaleBudgetC022", "lemmas.ShortGapBudgetC022", "lemmas.SeparatedMixingC022",
    "lemmas.SeparatedHorizonCountC022", "lemmas.ProfileHorizonBridgeC022",
    "LowAnnulus", "LateAnnularCriterion", "ExpectedTypes026b"]
COUNTS = {"expected_dependency_modules": 10, "expected_extension_dependency_modules": 13,
          "expected_target_modules": 31, "expected_generated_public_reports": 239,
          "expected_original_compile_reports": 66, "expected_setup_and_proof_command_count": 97,
          "expected_independent_expanded_contracts": 10, "expected_native_object_and_companion_count": 45}
CONTRACTS = {"ExpectedTypes": "da9eece5b13a584417b838b095becb6319f29d1c8b1972ebeb8f61f1e0e51f59",
             "ForwardExpectedTypes": "ddcf23a41fde28418e85d23706e3358d9641b5637a8c1f8e574b3b70a67a2ba1",
             "ExpectedTypes026b": "42688789f9df48685133e9a220cb5d5bc4db8148ec63858429ef3ed6ffbfb0bf"}
CONTROLS = ["source-bindings.json", "accepted-source-bindings.json", "dependency-provenance.json",
            "extension-dependencies.json", "source_inventory.py", "check.py", "prepared-workflow.yml"]
EXECUTABLES = {"lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
               "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
               "lake": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3"}
HEADER_SOURCE = {"url": "https://github.com/leanprover/lean4/blob/" + LEAN + "/src/library/module.cpp",
                 "git_blob": "be31567876a7965f01e6ff17f19709298b70caa8",
                 "layout": "olean_header lines106-144; v2 writer lines326-340; little-endian x86_64"}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique_json(data):
    def pairs(rows):
        out = {}
        for key, value in rows:
            need(key not in out, "duplicate JSON key: " + key)
            out[key] = value
        return out
    return json.loads(data, object_pairs_hook=pairs)


def safe_path(name):
    p = PurePosixPath(name)
    need(name and str(p) == name and not p.is_absolute() and ".." not in p.parts and
         "\\" not in name and not any(ord(c) < 32 for c in name), "unsafe path: " + repr(name))


def lean_inventory(text):
    """Independent bounded source scanner; strings/comments preserve positions."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        pair, c = text[i:i + 2], text[i]
        if depth:
            if pair in {"/-", "-/"}:
                depth += 1 if pair == "/-" else -1
                out.append("  "); i += 2; continue
            out.append("\n" if c == "\n" else " ")
        elif quoted:
            if c == "\\" and i + 1 < len(text):
                out.append(" " + ("\n" if text[i + 1] == "\n" else " ")); i += 2; continue
            if c == '"':
                quoted = False
            out.append("\n" if c == "\n" else " ")
        elif pair == "/-":
            depth = 1; out.append("  "); i += 2; continue
        elif pair == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.append(" " * (end - i)); i = end; continue
        elif c == '"':
            quoted = True; out.append(" ")
        else:
            out.append(c)
        i += 1
    need(not depth and not quoted, "unclosed Lean comment/string")
    code = "".join(out)
    need(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe)\b", code), "forbidden Lean token")
    need(not re.search(r"(?m)^\s*(elab|macro|syntax|run_cmd|opaque|instance|structure|inductive|class)\b", code),
         "unsupported source command")
    declarations, imports, prints, scopes = [], [], [], []
    for line_number, line in enumerate(code.splitlines(), 1):
        s = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", line.strip())
        if re.fullmatch(r"(?:public\s+)?import\s+[\w.]+", s):
            imports.append(s)
        elif m := re.fullmatch(r"namespace\s+([\w.]+)", s):
            scopes.append(("namespace", m[1]))
        elif m := re.fullmatch(r"(?:(?:public|noncomputable)\s+)?section(?:\s+(\w+))?", s):
            scopes.append(("section", m[1]))
        elif m := re.fullmatch(r"end(?:\s+([\w.]+))?", s):
            need(scopes, "unmatched Lean end")
            _, label = scopes.pop()
            need(m[1] is None or m[1] == label, "mismatched Lean scope")
        elif s.startswith("#"):
            m = re.fullmatch(r"#print\s+axioms\s+([\w.']+)", s)
            need(m is not None, "unsupported Lean # command")
            prints.append({"name": m[1], "line": line_number, "column": len(line) - len(line.lstrip())})
        elif m := re.match(r"((?:(?:private|protected|noncomputable|public)\s+)*)(theorem|lemma|def|abbrev)\s+([\w.']+)", s):
            if "private" not in m[1].split():
                prefix = ".".join(label for kind, label in scopes if kind == "namespace")
                name = m[3].removeprefix("_root_.") if m[3].startswith("_root_.") else ".".join(filter(None, [prefix, m[3]]))
                declarations.append({"kind": m[2], "name": name, "line": line_number})
    need(not any(kind == "namespace" for kind, _ in scopes), "unclosed Lean namespace")
    need(len({d["name"] for d in declarations}) == len(declarations), "duplicate public declaration")
    return {"public_declarations": declarations, "imports": imports, "original_prints": prints}


def axiom_reports(raw, filename, targets):
    messages = [unique_json(line) for line in raw.decode().splitlines() if line.strip()]
    need(len(messages) == len(targets), "diagnostic count: " + filename)
    reports = []
    for target in targets:
        name = target["name"]
        matches = [m for m in messages if m.get("data", "").startswith("'" + name + "' ")]
        need(len(matches) == 1, "unique named axiom report: " + name)
        message = matches[0]
        need(message.get("severity") == "information" and
             message.get("pos") == {"line": target["line"], "column": target["column"]} and
             PurePosixPath(message.get("fileName", "")).parts[-len(PurePosixPath(filename).parts):] ==
             PurePosixPath(filename).parts, "diagnostic severity/location: " + name)
        text = " ".join(message["data"].split())
        if text == "'" + name + "' does not depend on any axioms":
            axioms = []
        else:
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", text)
            need(match is not None, "unrecognized axiom report: " + name)
            axioms = [x.strip() for x in match[1].split(",") if x.strip()]
        need(len(set(axioms)) == len(axioms) and set(axioms) <= ALLOWED, "unapproved axiom: " + name)
        reports.append({**target, "axioms": axioms, "report": text})
    return reports


def native_header(data):
    # Layout read from pinned official source above, not inferred from artifact.
    need(len(data) >= 96, "native object shorter than header/root")
    magic, version, flags, lean_version, commit, address = struct.unpack("<5sBB33s40sQ", data[:88])
    need(magic == b"olean" and version == 2 and flags in {0, 1}, "native format/header flags")
    need(lean_version == b"4.33.1".ljust(33, b"\0") and commit == LEAN.encode(), "native version/build pin")
    need(address > 0 and address % 8 == 0, "native mapped-base alignment")
    return {"magic": "olean", "format": version, "flags": flags, "lean_version": "4.33.1",
            "lean_commit": commit.decode(), "mapped_base": address}


class Audit:
    def __init__(self, args):
        self.a = args
        self.report = {"schema": "e1191-026b-independent-artifact-authentication-v1", "session_id": SESSION,
                       "reviewed_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                       "source_commit": args.commit, "status": "IN_PROGRESS", "completed_checks": [],
                       "registered_H2_proved": False, "root_proved": False, "stock_verdict": None,
                       "authenticator_sha256": sha(Path(__file__).read_bytes()),
                       "limits": ["Offline evidence authentication; Lean is not executed by this script.",
                                  "Kernel evidence covers each target, not a fresh replay of the full import closure.",
                                  "Runtime archive/executable hashes are authenticated records; their large payloads are absent.",
                                  "Finite conditional results only; no registered H2, root, stock, filing, or merge verdict."]}

    def done(self, name, value=True):
        self.report["completed_checks"].append(name)
        self.report[name] = value

    def git(self, commit, path):
        safe_path(path)
        need(re.fullmatch(r"[0-9a-f]{40}", commit), "full Git commit required")
        return subprocess.check_output(["git", "-C", str(self.a.repo), "show", commit + ":" + path])

    def source(self):
        self.controls = {name: self.git(self.a.commit, REL + name) for name in CONTROLS}
        m = self.manifest = unique_json(self.controls["source-bindings.json"])
        need(sha(self.controls["source-bindings.json"]) == self.a.manifest_sha256, "reviewed manifest digest")
        need([r["module"] for r in m["sources"]] == MODULES, "exact 31-module order")
        need(all(m.get(k) == v for k, v in COUNTS.items()), "gate counts")
        for key in ["registered_H2_proved", "root_proved"]:
            need(m[key] is False, "research scope: " + key)
        need(m["stock_verdict"] is None and m["baseline_commit"] == BASE and
             m["extension_snapshot_commit"] == EXTENSION and m["lean_commit"] == LEAN and
             m["formal_conjectures_commit"] == FC and m["mathlib_commit"] == MATHLIB and
             m["executable_sha256"] == EXECUTABLES, "fixed source/runtime pins")
        for name, key in [("check.py", "driver_sha256"), ("source_inventory.py", "source_inventory_sha256"),
                          ("dependency-provenance.json", "dependency_provenance_sha256"),
                          ("extension-dependencies.json", "extension_dependencies_sha256"),
                          ("prepared-workflow.yml", "workflow_sha256")]:
            need(sha(self.controls[name]) == m[key], "bound control: " + name)
        need(self.controls["prepared-workflow.yml"] == self.git(self.a.commit, WORKFLOW), "active workflow bytes")
        accepted = unique_json(self.controls["accepted-source-bindings.json"])
        need(sha(self.controls["accepted-source-bindings.json"]) ==
             "522cf2af4848a40a2eb083050c28c7cf4ce8a3da1e95f200dd758634738506c4", "accepted 15-module manifest")
        need(m["sources"][:15] == accepted["sources"] and
             {n: m["audit_names"][n] for n in MODULES[:15]} == accepted["audit_names"], "unchanged accepted closure")
        need(m["sources"][15:28] == unique_json(self.controls["extension-dependencies.json"])["sources"], "legacy extension rows")
        self.sources, seen, bindings = {}, set(), []
        for row in m["sources"]:
            name = row["module"]
            raw = self.git(self.a.commit, row["candidate_path"])
            need((len(raw), sha(raw)) == (row["candidate_bytes"], row["candidate_sha256"]), "Git source bytes: " + name)
            need(row["stage_path"] == name.replace(".", "/") + ".lean", "stage path: " + name)
            need(lean_inventory(raw.decode()) == row["inventory"], "independent declaration inventory: " + name)
            need(set(row["internal_imports"]) <= seen, "topological imports: " + name)
            internal = [s.split()[-1] for s in row["inventory"]["imports"] if s.split()[-1].split(".")[0] not in {"Mathlib", "Init", "Std", "Lean", "Lake"}]
            need(internal == row["internal_imports"], "internal closure: " + name)
            need(row["native_module_companions_expected"] == raw.startswith(b"module\n"), "native source mode")
            if "original_commit" in row:
                original = self.git(row["original_commit"], row["original_path"])
                need(raw == original and git_blob(original) == row["original_blob"], "immutable original bytes: " + name)
            if "candidate_git_blob" in row:
                need(git_blob(raw) == row["candidate_git_blob"], "candidate Git blob: " + name)
            if name in CONTRACTS:
                need(sha(raw) == CONTRACTS[name], "literal independent contracts: " + name)
            public = [d["name"] for d in row["inventory"]["public_declarations"]]
            need(public == m["audit_names"][name], "complete public names: " + name)
            self.sources[name] = raw; seen.add(name)
            bindings.append({"module": name, "path": row["candidate_path"], "bytes": len(raw), "sha256": sha(raw), "git_blob": git_blob(raw)})
        need(sum(len(v) for v in m["audit_names"].values()) == 239 and
             sum(len(r["inventory"]["original_prints"]) for r in m["sources"]) == 66 and
             sum(len(m["audit_names"][n]) for n in CONTRACTS) == 10, "report and literal contract totals")
        self.done("committed_source_bindings", bindings)
        self.done("control_hashes", {name: sha(raw) for name, raw in self.controls.items()})

    def metadata(self):
        p = self.a.packet
        run = unique_json((p / "run.json").read_bytes())
        jobs = unique_json((p / "jobs.json").read_bytes())
        artifacts = unique_json((p / "artifacts.json").read_bytes())
        need(run["id"] == self.a.run_id and run["head_sha"] == self.a.commit and run["run_attempt"] == self.a.attempt and
             run["status"] == "completed" and run["path"] == WORKFLOW and
             run["repository"]["full_name"] == "tharunekam/math-work", "exact completed GitHub run identity")
        need(jobs["total_count"] == len(jobs["jobs"]) == 1, "one native job")
        job = jobs["jobs"][0]
        need(job["run_id"] == run["id"] and job["head_sha"] == self.a.commit and
             job["run_attempt"] == self.a.attempt and job["status"] == "completed", "job provenance")
        need(artifacts["total_count"] == len(artifacts["artifacts"]) == 1, "one source-bound artifact")
        a = artifacts["artifacts"][0]
        need(a["workflow_run"]["id"] == run["id"] and a["workflow_run"]["head_sha"] == self.a.commit and
             a["name"] == f"e1191-late-annular-026b-{run['id']}-{self.a.attempt}" and a["expired"] is False,
             "artifact provenance/name")
        self.success = run["conclusion"] == job["conclusion"] == "success"
        if self.success:
            need(all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]), "all workflow steps succeeded")
        self.done("github_metadata", {"run_id": run["id"], "job_id": job["id"], "artifact_id": a["id"],
                                      "run_attempt": self.a.attempt, "run_conclusion": run["conclusion"],
                                      "job_conclusion": job["conclusion"], "artifact_name": a["name"]})
        self.done("external_evidence_hashes", {n: sha((p / n).read_bytes()) for n in ["run.json", "jobs.json", "artifacts.json", "job.log"]})
        raw = (p / "artifact.zip").read_bytes()
        need(len(raw) == a["size_in_bytes"] and "sha256:" + sha(raw) == a["digest"], "actual ZIP API digest/size")
        self.done("archive", {"bytes": len(raw), "sha256": sha(raw)})

    def container(self, z):
        self.names = z.namelist()
        need(len(set(self.names)) == len(self.names) and z.testzip() is None, "ZIP duplicate or CRC failure")
        for info in z.infolist():
            safe_path(info.filename)
            need(not info.is_dir() and not info.flag_bits & 1 and
                 stat.S_IFMT(info.external_attr >> 16) in {0, stat.S_IFREG}, "nonregular/encrypted ZIP member")
        self.j = lambda name: unique_json(z.read(name))
        members = self.j("artifact-manifest.json")["files"]
        need(len({r["path"] for r in members}) == len(members) and
             {r["path"] for r in members} == set(self.names) - {"artifact-manifest.json"}, "complete artifact inventory")
        for row in members:
            raw = z.read(row["path"])
            need((len(raw), sha(raw)) == (row["bytes"], row["sha256"]), "artifact member digest: " + row["path"])
        self.done("whole_zip_inventory", {"members": len(self.names), "crc_verified": True, "payloads": members})

    def bound_artifact_sources(self, z):
        for name, raw in self.controls.items():
            need(z.read(name) == raw, "artifact/committed control: " + name)
        m, auth = self.manifest, self.j("source-authentication.json")
        self.auth = auth
        need(auth["harness_commit"] == self.a.commit and auth["baseline_commit"] == BASE and
             auth["extension_snapshot_commit"] == EXTENSION and auth["audit_names"] == m["audit_names"] and
             auth["accepted_baseline"] == m["accepted_baseline"], "source receipt bindings")
        for akey, mkey in [("driver_sha256", "driver_sha256"), ("inventory_sha256", "source_inventory_sha256"),
                           ("workflow_sha256", "workflow_sha256")]:
            need(auth[akey] == m[mkey], "source receipt control hash")
        need(auth["manifest_sha256"] == self.a.manifest_sha256 and auth["root_proved"] is False and
             auth["registered_H2_proved"] is False and auth["stock_verdict"] is None, "source receipt scope")
        need([r["module"] for r in auth["sources"]] == MODULES, "source receipt row order")
        self.expected_base = set(CONTROLS) | {"source-authentication.json", "artifact-manifest.json"}
        for row, bound in zip(m["sources"], auth["sources"]):
            name, path = row["module"], "sources/" + row["stage_path"]
            need(z.read(path) == self.sources[name] and all(bound.get(k) == v for k, v in row.items()), "archive source and receipt: " + name)
            public = m["audit_names"][name]
            audit_name = "Audit_" + name.replace(".", "_")
            raw = ("import " + name + "\n\n" + "\n".join("#print axioms " + n for n in public) + "\n").encode()
            audit_path = "audits/" + audit_name + ".lean"
            need(z.read(audit_path) == raw and bound["audit_source_sha256"] == sha(raw) and
                 bound["audit_name"] == audit_name and bound["public_names"] == public and
                 bound["original_prints"] == row["inventory"]["original_prints"], "complete generated audit source")
            self.expected_base.update([path, audit_path])
        self.done("archived_source_and_audit_bytes_match_pushed_git")

    def resources(self, raw, command):
        text = raw.decode()
        expected = '\tCommand being timed: "' + " ".join(command["executed_argv"][4:]) + '"'
        need(expected in text.splitlines(), "actual GNU time command: " + command.get("name", "extraction"))
        fields = {}
        for line in text.splitlines():
            for key in ["User time (seconds)", "System time (seconds)", "Elapsed (wall clock) time (h:mm:ss or m:ss)",
                        "Maximum resident set size (kbytes)", "Exit status"]:
                if line.strip().startswith(key + ": "):
                    fields[key] = line.strip()[len(key) + 2:]
        need(len(fields) == 5, "complete GNU time resources")
        exit_code = command["exit_code"]
        signal = re.search(r"Command terminated by signal (\d+)", text)
        need(type(exit_code) is int and exit_code >= 0, "recorded process exit code")
        if signal:
            need(exit_code == 128 + int(signal[1]), "signal and recorded exit code")
        else:
            need(int(fields["Exit status"]) == exit_code, "resource/recorded exit status")
        elapsed = 0.0
        for part in fields["Elapsed (wall clock) time (h:mm:ss or m:ss)"].split(":"):
            elapsed = 60 * elapsed + float(part)
        need(float(fields["User time (seconds)"]) >= 0 and float(fields["System time (seconds)"]) >= 0 and
             int(fields["Maximum resident set size (kbytes)"]) > 0 and
             math.isfinite(command["seconds"]) and 0 <= elapsed <= command["seconds"] + 1,
             "resource values and observed wall time")
        return fields

    def commands(self, z):
        cmds = self.cmds = self.j("commands.json")
        names = ["runtime-download", "runtime-extract", "runtime-version", "mathlib-cache"]
        names += [m.replace(".", "_") + s for m in MODULES for s in ["-compile", "-axioms", "-kernel"]]
        need([c["name"] for c in cmds] == names[:len(cmds)] and len(cmds) <= 97, "actual command prefix/order")
        need(all(c["exit_code"] == 0 for c in cmds[:-1]), "commands after a failed command")
        root = "/home/runner/work/math-work/math-work"
        runtime = "/home/runner/work/_temp/e1191-late-annular-026b-runtime"
        archive = runtime + "/lean-4.33.1-linux.tar.zst"
        setups = [["curl", "--fail", "--location", "--retry", "3", "--output", archive,
                   "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"],
                  ["tar", "--zstd", "-xf", archive, "-C", runtime], ["lean", "--version"], ["lake", "exe", "cache", "get"]]
        resource_rows, lean_paths = [], set()
        for index, c in enumerate(cmds):
            if index < 4:
                argv, seconds, cwd = setups[index], [1200, 300, 60, 2400][index], root + ("/formal" if index == 3 else "")
            else:
                module, mode = MODULES[(index - 4) // 3], (index - 4) % 3
                source = module.replace(".", "/") + ".lean"
                strict = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json"]
                argv = strict + ["-o", source[:-5] + ".olean", source] if mode == 0 else \
                    strict + ["Audit_" + module.replace(".", "_") + ".lean"] if mode == 1 else ["leanchecker", "-v", module]
                seconds, cwd = (300 if mode == 1 else 1200), root + "/stage"
                paths = c["LEAN_PATH"].split(":")
                need(paths[-1] == cwd and len(set(paths)) == len(paths) and
                     root + "/formal/.lake/packages/mathlib/.lake/build/lib/lean" in paths and
                     all(p.startswith(root + "/formal/") or p.startswith(runtime + "/") or p == cwd for p in paths), "pinned Lean search path")
                lean_paths.add(c["LEAN_PATH"])
            need(c["argv"] == argv and c["cwd"] == cwd and c["timeout_seconds"] == seconds, "exact command argv/cwd/deadline")
            expected = ["/usr/bin/time", "-v", "-o", root + "/result/" + c["name"] + ".resources",
                        "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
            need(c["executed_argv"] == expected, "actual time/timeout argv")
            dt.datetime.fromisoformat(c["started_utc"].replace("Z", "+00:00"))
            for suffix in ["stdout", "stderr", "resources"]:
                need(sha(z.read(c["name"] + "." + suffix)) == c[suffix + "_sha256"], "raw command stream digest")
            resource_rows.append({"name": c["name"], "resources": self.resources(z.read(c["name"] + ".resources"), c)})
        need(len(lean_paths) <= 1, "one fixed proof environment")
        logged = []
        for line in (self.a.packet / "job.log").read_text().splitlines():
            line = re.sub(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z ?", "", line)
            try:
                row = unique_json(line)
            except (ValueError, json.JSONDecodeError):
                continue
            if isinstance(row, dict) and "name" in row and "executed_argv" in row:
                logged.append(row)
        need(logged == cmds, "all raw job log command records")
        self.done("authenticated_commands", cmds)
        self.done("independent_resource_values", resource_rows)

    def extraction_runtime(self, z):
        m, j = self.manifest, self.j
        extraction = j("source-extraction.json")
        provenance = unique_json(self.controls["dependency-provenance.json"])
        need(extraction["exit_code"] == 0 and extraction["output_sha256"] == sha(self.sources["W96WeightInput"]), "original extraction exit/output")
        need(len(extraction["inputs"]) == len(provenance["extraction_inputs"]) == 2, "two extraction inputs")
        extraction_paths = {"extraction/W96WeightInput.lean"}
        for row, checked in zip(provenance["extraction_inputs"], extraction["inputs"]):
            need(all(checked.get(k) == v for k, v in row.items()), "bound extraction input row")
            raw = self.git(BASE, row["original_path"])
            name = "extraction/" + PurePosixPath(row["candidate_path"]).name
            need(z.read(name) == raw and sha(raw) == row["sha256"] and len(raw) == row["bytes"] and
                 git_blob(raw) == row["original_blob"], "original extraction input bytes")
            extraction_paths.add(name)
        root = "/home/runner/work/math-work/math-work"
        argv = extraction["argv"]
        need(len(argv) == 5 and PurePosixPath(argv[0]).name in {"python", "python3", "python3.12"} and argv[1] == "-I" and
             argv[2:4] == [root + "/harness/" + r["candidate_path"] for r in provenance["extraction_inputs"]] and
             argv[4] == root + "/result/extraction/W96WeightInput.lean", "exact original extractor argv")
        need(extraction["cwd"] == root and extraction["executed_argv"] == ["/usr/bin/time", "-v", "-o",
             root + "/result/extraction/regenerate.resources", "timeout", "--kill-after=30s", "60s", *argv], "extractor executed argv")
        for suffix in ["stdout", "stderr", "resources"]:
            name = "extraction/regenerate." + suffix
            need(sha(z.read(name)) == extraction[suffix + "_sha256"], "raw extraction stream")
            extraction_paths.add(name)
        need(z.read("extraction/regenerate.stderr") == b"" and
             z.read("extraction/regenerate.stdout") == (extraction["output_sha256"] + "\n").encode() and
             z.read("extraction/W96WeightInput.lean") == self.sources["W96WeightInput"], "original regenerated bytes")
        self.resources(z.read("extraction/regenerate.resources"), extraction)
        self.expected_base |= extraction_paths | {"source-extraction.json"}
        self.done("original_source_extraction", extraction)
        pins = j("runtime-pins.json")
        need(pins["formal_conjectures"] == FC and pins["mathlib"] == MATHLIB and
             pins["executable_sha256"] == EXECUTABLES and pins["packages"] == m["package_revisions"] and
             pins["lake_manifest_sha256"] == sha(z.read("lake-manifest.json")) == m["formal_manifest_sha256"], "runtime/package pins")
        packages = j("lake-manifest.json")["packages"]
        need(len(packages) == 9 and {p["name"]: p["rev"] for p in packages} == m["package_revisions"], "all nine package revisions")
        need(j("runtime-executables.json") == pins["executables"] and set(pins["executables"]) == set(EXECUTABLES), "same observed runtime binaries")
        for name, value in pins["executables"].items():
            need(value["sha256"] == EXECUTABLES[name] and value["bytes"] > 0 and
                 value["path"].endswith("/e1191-late-annular-026b-runtime/lean-4.33.1-linux/bin/" + name), "recorded executable pin")
        need(j("runtime-archive.json") == {"bytes": m["lean_archive_bytes"], "sha256": m["lean_archive_sha256"]}, "runtime release archive record")
        need(z.read("lean-toolchain").decode().strip() == "leanprover/lean4:v4.33.1" and
             LEAN in pins["lean_version"] and "4.33.1" in pins["lean_version"] and
             z.read("runtime-version.stdout").decode().strip() == pins["lean_version"] and
             z.read("runtime-version.stderr") == b"", "actual compiler version/toolchain")
        self.done("runtime_pin_records", pins)

    def gates(self, z):
        results = self.j("module-results.json")
        rows = results["modules"]
        need([r["module"] for r in rows] == MODULES[:len(rows)] and len(rows) <= 31, "completed module prefix")
        need(results["registered_H2_proved"] is False and results["stock_verdict"] is None, "result scope")
        reports, accepted_objects, completed = [], set(), []
        commands = {c["name"]: c for c in self.cmds}
        for source, result in zip(self.manifest["sources"], rows):
            name, slug = source["module"], source["module"].replace(".", "_")
            need(result["status"] == "ACCEPTED_RESEARCH" and result["source_sha256"] == source["candidate_sha256"] and
                 result["warnings"] == 0 and all(result[k] is True for k in ["strict_warning_check", "synchronous_elaboration", "independent_kernel"]), "module recorded gate")
            for suffix in ["compile", "axioms", "kernel"]:
                c = commands[slug + "-" + suffix]
                need(c["exit_code"] == 0 and z.read(c["name"] + ".stderr") == b"", "native gate exit/stderr")
            original = axiom_reports(z.read(slug + "-compile.stdout"), source["stage_path"], source["inventory"]["original_prints"])
            public = self.manifest["audit_names"][name]
            targets = [{"name": n, "line": k + 3, "column": 0} for k, n in enumerate(public)]
            generated = axiom_reports(z.read(slug + "-axioms.stdout"), "Audit_" + slug + ".lean", targets)
            need(original == result["original_compile_axioms"] and generated == result["axioms"], "independently parsed named reports")
            need(("replaying " + name) in z.read(slug + "-kernel.stdout").decode().splitlines(), "exact native kernel marker")
            base = "objects/" + source["stage_path"][:-5] + ".olean"
            expected = {base} | ({base + ".private", base + ".server"} if source["native_module_companions_expected"] else set())
            need({o["path"] for o in result["objects"]} == expected and len(result["objects"]) == len(expected), "module native inventory")
            for obj in result["objects"]:
                raw = z.read(obj["path"])
                need((len(raw), sha(raw)) == (obj["bytes"], obj["sha256"]), "actual accepted native object")
                native_header(raw)
            accepted_objects |= expected; reports += original + generated; completed.append(name)
        native_rows = []
        attempted_modules = set(MODULES[:max(0, (len(self.cmds) - 4 + 2) // 3)])
        all_allowed = set()
        for row in self.manifest["sources"]:
            if row["module"] in attempted_modules:
                base = "objects/" + row["stage_path"][:-5] + ".olean"
                all_allowed.add(base)
                if row["native_module_companions_expected"]:
                    all_allowed.update([base + ".private", base + ".server"])
        for path in self.names:
            if not path.startswith("objects/"):
                continue
            need(path in all_allowed, "native object outside attempted prefix")
            raw = z.read(path)
            native_rows.append({"path": path, "bytes": len(raw), "sha256": sha(raw),
                                "completed_gate": path in accepted_objects, "header": native_header(raw)})
        self.done("completed_modules", completed)
        self.done("independently_parsed_named_axioms", reports)
        self.done("actual_native_objects", native_rows)
        self.done("native_header_reference", HEADER_SOURCE)
        if self.success:
            need(len(rows) == 31 and len(self.cmds) == 97 and all(c["exit_code"] == 0 for c in self.cmds) and
                 len(reports) == 305 and len(native_rows) == 45, "complete native dimensions")
            need(results["status"] == "ACCEPTED_RESEARCH" and results["root_proved"] is False and
                 results["source_authentication_sha256"] == sha(z.read("source-authentication.json")) and
                 results["runtime_pins_sha256"] == sha(z.read("runtime-pins.json")) and
                 results["successful_setup_and_proof_commands"] == 97 and "failure.json" not in self.names, "complete result bindings")
            expected = self.expected_base | {"commands.json", "module-results.json", "runtime-archive.json",
                "runtime-executables.json", "runtime-pins.json", "lake-manifest.json", "lean-toolchain"} | accepted_objects
            expected |= {c["name"] + "." + suffix for c in self.cmds for suffix in ["stdout", "stderr", "resources"]}
            need(set(self.names) == expected and len(self.names) == 421, "exact complete ZIP inventory")
            self.report["status"] = "AUTHENTICATED_COMPLETE_RESEARCH_GATE"
        else:
            need("failure.json" in self.names, "failure receipt must preserve failed gate")
            self.report["failure"] = self.j("failure.json")
            self.report["status"] = "AUTHENTICATED_FAILED_RESEARCH_PREFIX"
            self.report["limits"].append("The failed gate and any later modules are not accepted; the original ZIP and raw failure streams remain intact.")

    def run(self):
        self.source()
        if self.a.preflight:
            self.report["status"] = "SOURCE_PREFLIGHT_ONLY_NO_NATIVE_ACCEPTANCE"
            return
        self.metadata()
        with zipfile.ZipFile(self.a.packet / "artifact.zip") as z:
            self.container(z)
            self.bound_artifact_sources(z)
            self.commands(z)
            self.extraction_runtime(z)
            self.gates(z)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, nargs="?")
    parser.add_argument("output", type=Path)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--run-id", type=int)
    parser.add_argument("--attempt", type=int, default=1)
    parser.add_argument("--manifest-sha256", default=MANIFEST_SHA)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    need(args.preflight or args.packet is not None and args.run_id is not None, "packet/run-id required")
    need(not args.output.exists(), "refusing to overwrite a prior authentication receipt")
    audit = Audit(args)
    try:
        audit.run()
    except Exception as error:
        audit.report.update(status="REJECTED_OR_INCOMPLETE_EVIDENCE", error={"type": type(error).__name__, "message": str(error)})
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as stream:
        json.dump(audit.report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({"status": audit.report["status"], "output": str(args.output),
                      "sha256": sha(args.output.read_bytes()), "error": audit.report.get("error")}))
    return 1 if audit.report["status"] == "REJECTED_OR_INCOMPLETE_EVIDENCE" else 0


if __name__ == "__main__":
    sys.exit(main())
