#!/usr/bin/env python3
"""Authenticate the complete pinned numerical-assembly hosted archive without Lean.

Only an observed successful GitHub run and its original artifact ZIP can pass.
All source, extraction, command, diagnostic, runtime and native-object evidence
is checked before this program writes its independent review. No compiler,
kernel checker, source extractor, artifact code or remote service is executed.
Git is used read-only to retrieve the exact committed source bytes.
"""

import argparse
import ast
import hashlib
import io
import json
import math
import re
import stat
import subprocess
import zipfile
from pathlib import Path, PurePosixPath

SESSION = "sess-20261211-2239-0366"
SOURCE_COMMIT = "c042eeb597076b54be2ac8880150de31b863de7d"
REVIEW_COMMIT = "b9e48d01c636caa4bc4a275c68e6e855f930b4ca"
RUN_ID = 48910279880
JOB_ID = 150423576833
RUN_ATTEMPT = 1
# Independently observed final GitHub run, job and original artifact metadata.
ARTIFACT_ID = 16587962769
ARTIFACT_BYTES = 5629470
ARTIFACT_SHA256 = "a73d0b82bb5ab8e243ac82eeabc3dab12fe76a87f8c27fa79008c6e70ad21798"

BASE = 'f1741d46df71efeb21c63c00227de8857a11f7b3'
REPOSITORY_ID = 1481102258
BRANCH = "swarm/problem-Erdos1191.erdos_1191.parts.i"
WORKFLOW_ID = 450559077
WORKFLOW_NAME = 'Verify finite Erdős 1191 numerical horizon assembly'
WORKFLOW_PATH = '.github/workflows/e1191-numerical-assembly-0366.yml'
WORKFLOW_SHA256 = '2273208c5acb8434efe7ed91b7377ac32c25907ab06cc91f9cb148f5ed4c361e'
REL = 'verification/erdos1191/numerical-assembly/session-0366/'
HARNESS_HASHES = {'check.py': '0cb2821d44ce8382132f3dc8e42328daddefd3c9499d3739966f04baf2763530', 'source_inventory.py': '915994d8c5e08c0b931cdcb57c721889d5a9038e71afe571135ad20670532a7b', 'source-bindings.json': '5b8c906cbd1984b4e1d55df7786cb2419024af0725e87637d6da4cdbb6926fe8', 'dependency-provenance.json': '3bc8bf2f0182ac1b6fcbe8f441321feed2f05bd9df1c80476b3a253427b3543b'}
SOURCE_REVIEW_SHA256 = '1127ad717d67974a5b7b473c3dd052964e09f8e0d457fd887460f76128a163c5'
SOURCE_REPAIR_REVIEW_SHA256 = '9e98f432fbd8911ddb5a026e8849c1572880fa6f9bfe7353a0b1bcd18070f579'
REVIEWED_SOURCE_REPAIRS = {
    'AnnularHorizonAssembly0366': [
        ('      single_le_sum (fun _ _ => Nat.zero_le _) he\n',
         '      single_le_sum (f := fun k => value b (4 ^ k)) (fun _ _ => Nat.zero_le _) he\n'),
        ('    (by dsimp [mcut]; omega) marks low_bounds remote_marks remote_bounds far\n',
         '    (Nat.succ_pos ((4 : ℕ) ^ (7 * t))) marks low_bounds remote_marks remote_bounds far\n'),
    ],
}
GENERATED_W96_SHA256 = "09c45b123949af64bccfc762c69d0b3598a15ea455f779e13ea8b8003921c8c8"
GENERATED_W96_BYTES = 43672
EXTRACTION_INPUTS = [
    {
        "candidate_path": REL + "deps/prepare_weight_input.py",
        "original_path": "research/math-fleet/workers/w9061606/h2-dyadic/prepare_weight_input.py",
        "original_commit": BASE,
        "original_blob": "27bf50528a6a82e3c46132a9adcbe63c876938f8",
        "bytes": 1404,
        "sha256": "c307b4734bcf5ab741700f2d872483e82aeab9d9533d48f8b7222001e263aa89",
    },
    {
        "candidate_path": REL + "deps/W96-source.lean",
        "original_path": "research/math-fleet/workers/w9061606/verification/warning-free/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1.lean",
        "original_commit": BASE,
        "original_blob": "cdee8a947b5807285b0800bb85ff051c98c31737",
        "bytes": 49777,
        "sha256": "c19239dad954f005c0fcd7de814af62475f8909b0801e26a06ddc6978526e193",
    },
]
MODULE_COUNTS = {'W96WeightInput': (38, 1), 'EndpointTriangle': (12, 5), 'DyadicMass': (2, 2), 'EndpointScale': (4, 2), 'CodeEnergy': (5, 5), 'lemmas.EndpointGapInvolution3727': (19, 0), 'lemmas.AssignedHorizonWeightCCA8': (2, 0), 'lemmas.AssignedProxyWeightCCA8': (10, 0), 'LowAnnularWeightBridge0366': (5, 0), 'LowAnnularProxyMass0366': (2, 0), 'UniformCounts': (3, 3), 'lemmas.WeightedFiberCauchyC022': (5, 4), 'lemmas.RemoteAnnularPartitionL8f5': (9, 0), 'lemmas.RemoteAnnularWindowL8f5': (2, 2), 'lemmas.RemoteAnnularSecondMomentL8f5': (1, 1), 'lemmas.WeightedMixedDegreeC022': (10, 0), 'lemmas.WeightedSumsetLowerC022': (8, 5), 'lemmas.WeightedSidonBridgeC022': (5, 5), 'lemmas.WeightedSidonCollisionC022': (30, 10), 'lemmas.ShortGapBudgetC022': (3, 3), 'lemmas.CloseScaleBudgetC022': (1, 1), 'lemmas.SeparatedMixingC022': (10, 6), 'lemmas.AssignedHorizonMassCCA8': (17, 0), 'lemmas.AssignedHorizonConcentrationCCA8': (9, 0), 'lemmas.SeparatedHorizonCountC022': (6, 5), 'lemmas.HorizonPairCapacityC022': (4, 4), 'lemmas.LocalHorizonCapacityC022': (4, 4), 'lemmas.LocalHorizonAllowanceC022': (6, 5), 'lemmas.ProxyShellBudgetC022': (4, 4), 'lemmas.ProfileHorizonBridgeC022': (7, 5), 'lemmas.LocalHorizonCriterionC022': (2, 2), 'AnnularStatistics0366': (7, 0), 'AnnularNumericalTest0366': (2, 0), 'AnnularHorizonAssembly0366': (1, 0), 'ExpectedTypes': (10, 0)}
COMPANION_MODULES = {'EndpointTriangle', 'UniformCounts', 'DyadicMass', 'W96WeightInput', 'EndpointScale', 'CodeEnergy', 'lemmas.EndpointGapInvolution3727'}
OWN_NAMES = {'AnnularStatistics0366': ['annulus_card_le', 'proxy_square_le', 'annular_proxy_second_moment_le', 'aligned_low_mass', 'aligned_low_second_moment_le', 'aligned_minimum_proxy_square_le', 'aligned_remote_population_le'], 'AnnularNumericalTest0366': ['aligned_error_bound', 'scalar_test'], 'AnnularHorizonAssembly0366': ['actual_annular_horizons'], 'ExpectedTypes': ['annulus_card_le', 'proxy_square_le', 'annular_proxy_second_moment_le', 'aligned_low_mass', 'aligned_low_second_moment_le', 'aligned_minimum_proxy_square_le', 'aligned_remote_population_le', 'aligned_error_bound', 'scalar_test', 'actual_annular_horizons']}
OWN_HASHES = {'AnnularStatistics0366': '3fa4d3a5acd2034a45b64eec1195adedba96abc07c8870f3b46a22300a360ef7', 'AnnularNumericalTest0366': 'b9ed7874a761005e54fc94d5ebf21444c4250b165069226022f6267692a2c703', 'AnnularHorizonAssembly0366': 'e345cc5a74a85fe4e066a2b4d32f6176b400b1f7a6c089eedf62ba71ed564c14', 'ExpectedTypes': '9663bb93b25f26a45bc76a804602e1f17febcfe3f5d8369058b6d86adee02ab5'}
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN_ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
LEAN_ARCHIVE_BYTES = 570405234
FC_MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
EXECUTABLES = {
    "lean": (9024, "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"),
    "leanchecker": (50896, "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"),
    "lake": (13840, "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3"),
}
# This order is the pinned Lake LEAN_PATH order, not manifest dictionary order.
PACKAGES = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
WORK = "/home/runner/work/math-work/math-work"
RUNTIME = '/home/runner/work/_temp/e1191-numerical-assembly-0366-runtime'
RUNTIME_ARCHIVE = RUNTIME + "/lean-4.33.1-linux.tar.zst"
RUNTIME_ROOT = RUNTIME + "/lean-4.33.1-linux"
SCOPE = 'actual finite numerical collision test and horizon counts only'
SETUP = {
    "runtime-download": (["curl", "--fail", "--location", "--retry", "3", "--output", RUNTIME_ARCHIVE,
                          "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"], 1200, WORK),
    "runtime-extract": (["tar", "--zstd", "-xf", RUNTIME_ARCHIVE, "-C", RUNTIME], 300, WORK),
    "runtime-version": (["lean", "--version"], 60, WORK),
    "mathlib-cache": (["lake", "exe", "cache", "get"], 2400, WORK + "/formal"),
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        need(key not in obj, "duplicate JSON key: " + key)
        obj[key] = value
    return obj


def bad_constant(value):
    raise RuntimeError("non-finite JSON constant: " + value)


def read_json(data):
    return json.loads(data, object_pairs_hook=unique_object, parse_constant=bad_constant)


def safe_member(name):
    path = PurePosixPath(name)
    need(bool(name) and not path.is_absolute() and str(path) == name and
         all(part not in {".", ".."} and not part.startswith(".") for part in path.parts) and
         "\\" not in name and "\0" not in name, "safe relative archive member: " + name)


def module_path(name, suffix=".lean"):
    return name.replace(".", "/") + suffix


def blank_comments_and_strings(text):
    """Independent bounded lexical pass; preserve every line/column position."""
    out, pos, depth, string = [], 0, 0, False
    while pos < len(text):
        pair, char = text[pos:pos + 2], text[pos]
        if depth:
            if pair in {"/-", "-/"}:
                depth += 1 if pair == "/-" else -1
                out.append("  ")
                pos += 2
            else:
                out.append("\n" if char == "\n" else " ")
                pos += 1
        elif string:
            out.append("\n" if char == "\n" else " ")
            pos += 1
            if char == "\\" and pos < len(text):
                out.append("\n" if text[pos] == "\n" else " ")
                pos += 1
            elif char == '"':
                string = False
        elif pair == "/-":
            depth = 1
            out.append("  ")
            pos += 2
        elif pair == "--":
            end = text.find("\n", pos)
            end = len(text) if end < 0 else end
            out.append(" " * (end - pos))
            pos = end
        elif char == '"':
            string = True
            out.append(" ")
            pos += 1
        else:
            out.append(char)
            pos += 1
    need(depth == 0 and not string, "unterminated source comment/string")
    return "".join(out)


def independent_inventory(data):
    code = blank_comments_and_strings(data.decode())
    need(re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", code) is None, "forbidden source proof token")
    need(re.search(r"(?m)^\s*(?:elab|macro|syntax|run_cmd|opaque|instance|structure|inductive|class)\b", code) is None,
         "unsupported source declaration or metaprogramming")
    scopes, publics, imports, prints = [], [], [], []
    for line_number, raw in enumerate(code.splitlines(), 1):
        line = raw.strip()
        line = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", line)
        if not line:
            continue
        if re.fullmatch(r"(?:public )?import [A-Za-z_][A-Za-z0-9_.]*", line):
            imports.append(line)
            continue
        namespace = re.fullmatch(r"namespace ([A-Za-z_][A-Za-z0-9_.]*)", line)
        section = re.fullmatch(r"(?:(?:public|noncomputable) )?section(?: ([A-Za-z_][A-Za-z0-9_]*))?", line)
        if namespace or section:
            scopes.append(("namespace" if namespace else "section", (namespace or section)[1]))
            continue
        end = re.fullmatch(r"end(?: ([A-Za-z_][A-Za-z0-9_.]*))?", line)
        if end:
            need(bool(scopes), "unmatched Lean end")
            _, label = scopes.pop()
            need(end[1] is None or end[1] == label, "mismatched Lean end")
            continue
        if line.startswith("#"):
            match = re.fullmatch(r"#print axioms ([A-Za-z_][A-Za-z0-9_'.]*)", line)
            need(match is not None, "unexpected source command")
            prints.append({"name": match[1], "line": line_number, "column": len(raw) - len(raw.lstrip())})
            continue
        match = re.match(r"((?:(?:private|protected|public|noncomputable)\s+)*)(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b", line)
        if match and "private" not in match[1].split():
            prefix = [label for kind, label in scopes if kind == "namespace"]
            full = match[3].removeprefix("_root_.") if match[3].startswith("_root_.") else ".".join([*prefix, match[3]])
            publics.append({"kind": match[2], "name": full, "line": line_number})
    need(not any(kind == "namespace" for kind, _ in scopes), "unclosed Lean namespace")
    names = [row["name"] for row in publics]
    need(len(names) == len(set(names)) and all(row["name"] in names for row in prints), "complete unique public inventory")
    return {"public_declarations": publics, "imports": imports, "original_prints": prints}


def public_headers(data):
    """Read the complete reviewed headers, skipping every type-level let :=.

    The owned API uses ordinary theorem/definition headers with simple let
    bindings, not default argument or record-update assignments. The scanner
    consumes each let's assignment before selecting the declaration's proof
    delimiter, so all scalar and outer let-bound conclusions are included.
    """
    code = blank_comments_and_strings(data.decode())
    headers = {}
    for declaration in re.finditer(r"(?m)^(?:noncomputable )?(def|theorem) ([A-Za-z0-9_]+)\b", code):
        pending_lets, separator = 0, None
        for token in re.finditer(r"\blet\b|:=", code[declaration.end():]):
            if token[0] == "let":
                pending_lets += 1
            elif pending_lets:
                pending_lets -= 1
            else:
                separator = declaration.end() + token.start()
                break
        need(separator is not None and pending_lets == 0, "complete owned declaration proof delimiter")
        headers[declaration[2]] = " ".join(code[declaration.start():separator].split())
    return headers


def named_reports(data, filename, targets, recorded):
    messages = [read_json(line) for line in data.splitlines() if line.strip()]
    need(len(messages) == len(targets) == len(recorded), "exact axiom report count: " + filename)
    need([row["name"] for row in recorded] == [row["name"] for row in targets], "recorded axiom inventory")
    checked = []
    for target, record in zip(targets, recorded):
        full = target["name"]
        matches = [row for row in messages if row.get("severity") == "information" and
                   row.get("fileName") in {filename, WORK + "/stage/" + filename} and
                   row.get("pos") == {"line": target["line"], "column": target["column"]} and
                   row.get("data", "").startswith("'" + full + "' ")]
        need(len(matches) == 1, "unique axiom name/file/position: " + full)
        report = " ".join(matches[0]["data"].split())
        match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", report)
        empty = report == "'" + full + "' does not depend on any axioms"
        need(empty or match is not None, "recognized axiom report")
        used = [] if empty else [part.strip() for part in match[1].split(",") if part.strip()]
        need(len(used) == len(set(used)) and set(used) <= ALLOWED_AXIOMS and
             record == {**target, "axioms": used, "report": report}, "allowed exact actual axiom report: " + full)
        checked.append({**target, "file": filename, "axioms": used})
    return checked


def checked_command(record, argv, seconds, cwd, prefix, files, require_lean_path=None):
    executed = ["/usr/bin/time", "-v", "-o", WORK + "/result/" + prefix + ".resources",
                "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
    need(record["argv"] == argv and record["executed_argv"] == executed and record["cwd"] == cwd,
         "exact executed command: " + prefix)
    if prefix != "extraction/regenerate":
        need(set(record) == {"name", "argv", "executed_argv", "cwd", "started_utc", "timeout_seconds",
                             "exit_code", "seconds", "stdout_sha256", "stderr_sha256", "resources_sha256", "LEAN_PATH"},
             "complete command record: " + prefix)
        need(record["timeout_seconds"] == seconds, "command timeout: " + prefix)
        need(record["LEAN_PATH"] == require_lean_path, "exact import path: " + prefix)
    else:
        need(set(record) == {"argv", "executed_argv", "cwd", "started_utc", "seconds", "exit_code",
                             "stdout_sha256", "stderr_sha256", "resources_sha256", "inputs", "output_sha256"},
             "complete original extraction command record")
    need(record["exit_code"] == 0 and isinstance(record["seconds"], (int, float)) and
         math.isfinite(record["seconds"]) and record["seconds"] > 0 and
         re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", record["started_utc"]),
         "successful measured command: " + prefix)
    for extension in ("stdout", "stderr", "resources"):
        need(sha(files[prefix + "." + extension]) == record[extension + "_sha256"], "actual stream digest: " + prefix)
    lines = files[prefix + ".resources"].decode().splitlines()
    need(lines.count('\tCommand being timed: "' + " ".join(executed[4:]) + '"') == 1 and
         lines.count("\tExit status: 0") == 1 and len([line for line in lines if "Exit status:" in line]) == 1,
         "resource command and exit: " + prefix)
    memory = [re.fullmatch(r"\s*Maximum resident set size \(kbytes\): (\d+)", line) for line in lines]
    memory = [int(match[1]) for match in memory if match]
    need(len(memory) == 1 and memory[0] > 0, "recorded resident memory: " + prefix)
    return {**record, "maximum_resident_set_KiB": memory[0]}


def regenerate_w96(script, original):
    """Reconstruct the reviewed extractor's literal slicing; execute no code."""
    tree = ast.parse(script.decode())
    assignments = [node for node in tree.body if isinstance(node, ast.Assign) and
                   any(isinstance(target, ast.Name) and target.id == "imports" for target in node.targets)]
    need(len(assignments) == 1, "original extractor imports literal")
    imports = ast.literal_eval(assignments[0].value)
    need(isinstance(imports, str), "literal extraction imports")
    source = original.decode()
    start = source.index("-- Proof of Erdos1191.")
    end = source.index("end W96PeakEndpointUpper") + len("end W96PeakEndpointUpper")
    need(start < end, "original W96 extraction boundaries")
    return (imports + source[start:end] +
            "\nend W96RegularEndpoint\n\n#print axioms W96RegularEndpoint.W96PeakEndpointUpper.mark_weight_square\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--packet", required=True, type=Path,
                        help="contains artifact.zip and raw run.json, jobs.json, artifacts.json")
    parser.add_argument("--zip", type=Path, dest="zip_path", help="optional original archive at another local path")
    args = parser.parse_args()
    need(all(value is not None for value in (SOURCE_COMMIT, REVIEW_COMMIT, RUN_ID, JOB_ID, WORKFLOW_ID, ARTIFACT_ID, ARTIFACT_BYTES, ARTIFACT_SHA256)),
         "successful artifact pins are not yet observed; no authentication result can be written")
    repo, packet = args.repo.resolve(), args.packet.resolve()

    def git_bytes(commit, path):
        return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])

    metadata = {name: (packet / name).read_bytes() for name in ("run.json", "jobs.json", "artifacts.json")}
    run, jobs, artifacts = [read_json(metadata[name]) for name in ("run.json", "jobs.json", "artifacts.json")]
    need(run["id"] == RUN_ID and run["run_attempt"] == RUN_ATTEMPT and run["head_sha"] == SOURCE_COMMIT and
         run["head_branch"] == BRANCH, "exact run and source identity")
    need(run["workflow_id"] == WORKFLOW_ID and run["path"] == WORKFLOW_PATH and
         run["name"] == WORKFLOW_NAME and run["event"] == "push", "exact workflow identity")
    need(run["repository"]["id"] == REPOSITORY_ID and run["repository"]["full_name"] == "tharunekam/math-work" and
         run["head_repository"]["id"] == REPOSITORY_ID, "run repository identity")
    need(run["status"] == "completed" and run["conclusion"] == "success", "genuine successful completed run")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "complete job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == JOB_ID and job["run_id"] == RUN_ID and job["run_attempt"] == RUN_ATTEMPT and
         job["head_sha"] == SOURCE_COMMIT and job["head_branch"] == BRANCH and job["name"] == "numerical-assembly" and
         job["workflow_name"] == WORKFLOW_NAME, "exact hosted job identity")
    need(job["status"] == "completed" and job["conclusion"] == "success" and bool(job["steps"]) and
         all(step["status"] == "completed" and step["conclusion"] == "success" for step in job["steps"]),
         "successful job and every step")
    need(artifacts["total_count"] == len(artifacts["artifacts"]) == 1, "complete artifact inventory")
    artifact = artifacts["artifacts"][0]
    need(artifact["id"] == ARTIFACT_ID and artifact["name"] == f"e1191-numerical-assembly-0366-{RUN_ID}-{RUN_ATTEMPT}" and
         artifact["size_in_bytes"] == ARTIFACT_BYTES and artifact["digest"] == "sha256:" + ARTIFACT_SHA256,
         "observed artifact identity and SHA256")
    origin = artifact["workflow_run"]
    need(origin["id"] == RUN_ID and origin["head_sha"] == SOURCE_COMMIT and origin["head_branch"] == BRANCH and
         origin["repository_id"] == REPOSITORY_ID and origin["head_repository_id"] == REPOSITORY_ID,
         "artifact provenance")
    zip_bytes = (args.zip_path or packet / "artifact.zip").read_bytes()
    need(len(zip_bytes) == ARTIFACT_BYTES and sha(zip_bytes) == ARTIFACT_SHA256, "actual original ZIP digest")
    command_names = [*SETUP, *(module.replace(".", "_") + "-" + kind
                              for module in MODULE_COUNTS for kind in ("compile", "axioms", "kernel"))]
    required = {
        "artifact-manifest.json", *HARNESS_HASHES, "commands.json", "source-authentication.json", "source-extraction.json",
        "runtime-pins.json", "module-results.json", "runtime-archive.json", "runtime-executables.json",
        "lake-manifest.json", "lean-toolchain", "extraction/prepare_weight_input.py", "extraction/W96-source.lean",
        "extraction/W96WeightInput.lean",
        *("sources/" + module_path(module) for module in MODULE_COUNTS),
        *("audits/Audit_" + module.replace(".", "_") + ".lean" for module in MODULE_COUNTS),
        *(prefix + "." + ext for prefix in [*command_names, "extraction/regenerate"]
          for ext in ("stdout", "stderr", "resources")),
    }
    with zipfile.ZipFile(io.BytesIO(zip_bytes)) as archive:
        names = archive.namelist()
        need(len(names) == len(set(names)), "no duplicate ZIP members")
        for info in archive.infolist():
            safe_member(info.filename)
            need(not info.is_dir() and not (info.flag_bits & 1) and
                 stat.S_IFMT(info.external_attr >> 16) in {0, stat.S_IFREG}, "regular unencrypted non-link member")
        need(archive.testzip() is None, "all ZIP CRCs")
        files = {name: archive.read(name) for name in names}
    native_names = {name for name in files if name.startswith("objects/")}
    expected_native = {"objects/" + module_path(module, ".olean") for module in MODULE_COUNTS}
    expected_native |= {"objects/" + module_path(module, ".olean") + suffix
                        for module in COMPANION_MODULES for suffix in (".private", ".server")}
    need(native_names == expected_native and set(files) == required | native_names, "complete successful ZIP inventory")
    for name in native_names:
        matches = [module for module in MODULE_COUNTS if
                   name == "objects/" + module_path(module, ".olean") or
                   name.startswith("objects/" + module_path(module, ".olean") + ".")]
        need(len(matches) == 1, "known native object or companion: " + name)
    manifest_entries = read_json(files["artifact-manifest.json"])["files"]
    need(len(manifest_entries) == len(files) - 1 and
         len({row["path"] for row in manifest_entries}) == len(manifest_entries) and
         {row["path"] for row in manifest_entries} == set(files) - {"artifact-manifest.json"}, "full manifest coverage")
    for entry in manifest_entries:
        need(set(entry) == {"path", "bytes", "sha256"} and len(files[entry["path"]]) == entry["bytes"] and
             sha(files[entry["path"]]) == entry["sha256"], "actual archived member hash: " + entry["path"])

    need(sha(git_bytes(SOURCE_COMMIT, WORKFLOW_PATH)) == WORKFLOW_SHA256, "reviewed committed workflow")
    for name, digest in HARNESS_HASHES.items():
        need(files[name] == git_bytes(SOURCE_COMMIT, REL + name) and sha(files[name]) == digest,
             "exact committed harness: " + name)
    source_review = git_bytes(REVIEW_COMMIT, REL + "source-review.json")
    need(sha(source_review) == SOURCE_REVIEW_SHA256, "historical independent source review")
    repair_review = git_bytes(SOURCE_COMMIT, REL + "source-review-repair.json")
    need(sha(repair_review) == SOURCE_REPAIR_REVIEW_SHA256, "exact historical two-line repair review")
    manifest, provenance, binding = [read_json(files[name]) for name in
                                      ("source-bindings.json", "dependency-provenance.json", "source-authentication.json")]
    need(manifest["baseline_commit"] == provenance["baseline_commit"] == binding["baseline_commit"] == BASE and
         binding["harness_commit"] == SOURCE_COMMIT, "exact source and original baseline commits")
    need(manifest["session_id"] == provenance["session_id"] == binding["session_id"] == SESSION, "source session identity")
    need(binding["driver_sha256"] == HARNESS_HASHES["check.py"] and
         binding["manifest_sha256"] == HARNESS_HASHES["source-bindings.json"] and
         binding["inventory_sha256"] == manifest["source_inventory_sha256"] == HARNESS_HASHES["source_inventory.py"] and
         manifest["dependency_provenance_sha256"] == HARNESS_HASHES["dependency-provenance.json"], "source binding hashes")
    need(manifest["canonical_snapshot"] == binding["canonical_snapshot"] and
         manifest["canonical_snapshot"]["canonical_lookup_in_this_workflow"] is False and
         manifest["canonical_snapshot"]["registered_stock_checker_run"] is False, "historical canonical metadata boundary")
    for record in (manifest, binding):
        need(record["registered_H2_proved"] is False and record["root_proved"] is False and
             record["stock_verdict"] is None and record["scope"] == SCOPE, "finite-support scope boundary")
    need(provenance["registered_H2_proved"] is False and provenance["root_proved"] is False, "provenance scope")
    need(manifest["expected_dependency_modules"] == 31 and manifest["expected_target_modules"] == 35 and
         manifest["expected_generated_public_reports"] == 265 and manifest["expected_original_compile_reports"] == 84 and
         manifest["expected_setup_and_proof_command_count"] == 109, "complete source and command counts")
    need(manifest["formal_conjectures_commit"] == FC and manifest["mathlib_commit"] == PACKAGES["mathlib"] and
         manifest["lean_version"] == "4.33.1" and manifest["lean_commit"] == LEAN and
         manifest["lean_archive_sha256"] == LEAN_ARCHIVE_SHA256 and manifest["lean_archive_bytes"] == LEAN_ARCHIVE_BYTES and
         manifest["formal_manifest_sha256"] == FC_MANIFEST_SHA256 and manifest["package_revisions"] == PACKAGES and
         manifest["executable_sha256"] == {k: v[1] for k, v in EXECUTABLES.items()}, "all manifest runtime pins")
    need([row["module"] for row in manifest["sources"]] == list(MODULE_COUNTS) and
         [row["module"] for row in binding["sources"]] == list(MODULE_COUNTS) and
         [row["module"] for row in provenance["sources"]] == list(MODULE_COUNTS)[:31], "complete source module order")
    need(provenance["extraction_inputs"] == EXTRACTION_INPUTS, "exact extraction input declarations")
    extraction = read_json(files["source-extraction.json"])
    need(len(extraction["inputs"]) == 2, "two actually authenticated extraction inputs")
    for expected, observed in zip(EXTRACTION_INPUTS, extraction["inputs"]):
        data = files["extraction/" + Path(expected["candidate_path"]).name]
        original = git_bytes(BASE, expected["original_path"])
        need(data == original == git_bytes(SOURCE_COMMIT, expected["candidate_path"]) and
             len(data) == expected["bytes"] and sha(data) == expected["sha256"] and
             git_blob(data) == expected["original_blob"], "actual frozen extraction input")
        need(observed == {**expected, "checked_baseline_sha256": sha(data), "checked_baseline_bytes": len(data)},
             "observed extraction input binding")
    regenerated = regenerate_w96(files["extraction/prepare_weight_input.py"], files["extraction/W96-source.lean"])
    need(len(regenerated) == GENERATED_W96_BYTES and sha(regenerated) == GENERATED_W96_SHA256 and
         regenerated == files["extraction/W96WeightInput.lean"] == files["sources/W96WeightInput.lean"],
         "independently reconstructed original W96 source")
    need(extraction["output_sha256"] == GENERATED_W96_SHA256 and
         files["extraction/regenerate.stdout"] == (GENERATED_W96_SHA256 + "\n").encode() and
         files["extraction/regenerate.stderr"] == b"" and
         provenance["extraction_stdout"] == GENERATED_W96_SHA256 + "\n" and
         provenance["extraction_stderr"] == "" and provenance["extraction_exit"] == 0,
         "actual source extraction output and streams")
    extraction_argv = ["/usr/bin/python3", "-I", WORK + "/harness/" + EXTRACTION_INPUTS[0]["candidate_path"],
                       WORK + "/harness/" + EXTRACTION_INPUTS[1]["candidate_path"],
                       WORK + "/result/extraction/W96WeightInput.lean"]
    extraction_receipt = checked_command(extraction, extraction_argv, 60, WORK, "extraction/regenerate", files)

    frozen = {row["module"]: row for row in provenance["sources"]}
    sources, inventories, audit_sources, signature_checks = {}, {}, {}, []
    for row, bound in zip(manifest["sources"], binding["sources"]):
        name, relative = row["module"], module_path(row["module"])
        data = files["sources/" + relative]
        need(data == git_bytes(SOURCE_COMMIT, row["candidate_path"]) and len(data) == row["candidate_bytes"] and
             sha(data) == row["candidate_sha256"] and row["stage_path"] == relative, "exact compiled source: " + name)
        if name in frozen:
            need(all(row.get(k) == v for k, v in frozen[name].items()), "frozen dependency row")
            original = git_bytes(BASE, row["original_path"])
            need(row["original_commit"] == BASE and original == data and git_blob(data) == row["original_blob"],
                 "immutable original source including generated W96 baseline: " + name)
            if name == "W96WeightInput":
                need(row["origin"] == "deterministic_original_extraction" and data == regenerated, "generated original dependency")
            else:
                need(row["origin"] == "immutable_dependency", "immutable dependency origin")
        else:
            need(row["origin"] == ("independent_contracts" if name == "ExpectedTypes" else "new_component") and
                 sha(data) == OWN_HASHES[name], "reviewed owned source bytes")
            original = git_bytes(REVIEW_COMMIT, row["candidate_path"])
            need(public_headers(original) == public_headers(data) and list(public_headers(data)) == OWN_NAMES[name],
                 "unchanged exact public signatures: " + name)
            expected = original
            repairs = REVIEWED_SOURCE_REPAIRS.get(name, [])
            for before, after in repairs:
                need(expected.count(before.encode()) == 1, "unique reviewed proof-body replacement")
                expected = expected.replace(before.encode(), after.encode(), 1)
            need(data == expected, "owned bytes equal initial candidate plus only exact reviewed proof-body replacements")
            signature_checks.append({"module": name, "headers": public_headers(data),
                                     "headers_match_initial_reviewed_commit": True,
                                     "initial_reviewed_source_sha256": sha(original),
                                     "accepted_source_sha256": sha(data), "reviewed_body_replacement_count": len(repairs),
                                     "all_other_source_bytes_unchanged": True})
        actual = independent_inventory(data)
        need(actual == row["inventory"], "independent full declaration inventory: " + name)
        dependencies = [line.split()[-1] for line in actual["imports"] if
                        line.split()[-1].split(".")[0] not in {"Mathlib", "Init", "Std", "Lean", "Lake"}]
        need(row["internal_imports"] == dependencies and set(dependencies) <= set(sources),
             "complete topological import closure: " + name)
        need(row["native_module_companions_expected"] == data.startswith(b"module\n") == (name in COMPANION_MODULES),
             "exact source module-object format")
        publics = [declaration["name"] for declaration in actual["public_declarations"]]
        need((len(publics), len(actual["original_prints"])) == MODULE_COUNTS[name], "complete public/original print counts")
        if name in OWN_NAMES:
            namespace = "NumericalAssemblyExpected0366" if name == "ExpectedTypes" else name
            need(publics == [namespace + "." + short for short in OWN_NAMES[name]], "exact owned public exports")
        audit_name = "Audit_" + name.replace(".", "_")
        audit = ("import " + name + "\n\n" + "\n".join("#print axioms " + full for full in publics) + "\n").encode()
        need(files["audits/" + audit_name + ".lean"] == audit, "independently regenerated audit: " + name)
        need(bound == {**row, "public_names": publics, "original_prints": actual["original_prints"],
                       "audit_name": audit_name, "audit_source_sha256": sha(audit),
                       "baseline_signature_comparison": "identical immutable bytes" if row["origin"] == "immutable_dependency" else None},
             "complete exact source-authentication row: " + name)
        sources[name], inventories[name], audit_sources[name] = row, actual, audit
    audit_names = {name: [item["name"] for item in inventories[name]["public_declarations"]] for name in MODULE_COUNTS}
    need(manifest["audit_names"] == binding["audit_names"] == audit_names and
         sum(map(len, audit_names.values())) == 265 and
         sum(len(value["original_prints"]) for value in inventories.values()) == 84, "all 265 generated and 84 original reports")

    runtime = read_json(files["runtime-pins.json"])
    need(runtime["formal_conjectures"] == FC and runtime["mathlib"] == PACKAGES["mathlib"] and
         runtime["packages"] == PACKAGES, "pinned runtime and all nine actual packages")
    version = f"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit {LEAN}, Release)"
    need(runtime["lean_version"] == version and files["runtime-version.stdout"].decode().strip() == version and
         files["runtime-version.stderr"] == b"", "actual compiler version")
    executable_receipts = read_json(files["runtime-executables.json"])
    expected_executables = {name: {"path": RUNTIME_ROOT + "/bin/" + name, "bytes": size, "sha256": digest}
                            for name, (size, digest) in EXECUTABLES.items()}
    need(runtime["executables"] == executable_receipts == expected_executables and
         runtime["executable_sha256"] == {name: value[1] for name, value in EXECUTABLES.items()},
         "actual executable paths, sizes and hashes")
    archive_receipt = read_json(files["runtime-archive.json"])
    need(archive_receipt == {"bytes": LEAN_ARCHIVE_BYTES, "sha256": LEAN_ARCHIVE_SHA256}, "recorded hosted Lean archive")
    need(sha(files["lake-manifest.json"]) == FC_MANIFEST_SHA256 and runtime["lake_manifest_sha256"] == FC_MANIFEST_SHA256,
         "actual pinned Lake manifest bytes")
    packages = read_json(files["lake-manifest.json"])["packages"]
    need(len(packages) == 9 and {item["name"]: item["rev"] for item in packages} == PACKAGES,
         "all nine manifest package revisions")
    need(files["lean-toolchain"] == b"leanprover/lean4:v4.33.1\n", "actual pinned toolchain file")

    commands = read_json(files["commands.json"])
    need(len(commands) == 109 and [row["name"] for row in commands] == command_names, "all 109 setup/proof commands")
    import_path = [WORK + "/formal/.lake/packages/" + package + "/.lake/build/lib/lean" for package in PACKAGES]
    import_path += [WORK + "/formal/.lake/build/lib/lean", RUNTIME_ROOT + "/lib/lean", WORK + "/stage"]
    import_path = ":".join(import_path)
    proof_commands = {module.replace(".", "_") + "-" + kind: (module, kind)
                      for module in MODULE_COUNTS for kind in ("compile", "axioms", "kernel")}
    command_summary = []
    for record in commands:
        name = record["name"]
        if name in SETUP:
            argv, timeout, cwd = SETUP[name]
            environment = None
        else:
            module, kind = proof_commands[name]
            if kind == "compile":
                argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o",
                        module_path(module, ".olean"), module_path(module)]
            elif kind == "axioms":
                argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                        "Audit_" + module.replace(".", "_") + ".lean"]
            else:
                argv = ["leanchecker", "-v", module]
            timeout, cwd, environment = (300 if kind == "axioms" else 1200), WORK + "/stage", import_path
            need(files[name + ".stderr"] == b"", "empty actual proof stderr: " + name)
            if kind == "kernel":
                need(files[name + ".stdout"].decode().splitlines().count("replaying " + module) == 1,
                     "actual target kernel replay marker: " + module)
            else:
                messages = [read_json(line) for line in files[name + ".stdout"].splitlines() if line.strip()]
                need(all(row.get("severity") == "information" for row in messages), "zero warnings/errors: " + name)
        command_summary.append(checked_command(record, argv, timeout, cwd, name, files, environment))

    result = read_json(files["module-results.json"])
    need(result["session_id"] == SESSION and result["status"] == "ACCEPTED_RESEARCH" and
         [row["module"] for row in result["modules"]] == list(MODULE_COUNTS), "complete successful research result")
    need(result["registered_H2_proved"] is False and result["root_proved"] is False and result["stock_verdict"] is None and
         result["scope"] == SCOPE and result["successful_setup_and_proof_commands"] == 109 and
         result["independent_kernel_scope"] == "each of thirty-five actual target modules; not a replay of the full Mathlib import closure",
         "exact finite result and kernel scope")
    need(result["source_authentication_sha256"] == sha(files["source-authentication.json"]) and
         result["runtime_pins_sha256"] == sha(files["runtime-pins.json"]), "complete source/runtime result binding")
    generated_reports, original_reports, objects = [], [], []
    for record in result["modules"]:
        name, slug = record["module"], record["module"].replace(".", "_")
        need(record["status"] == "ACCEPTED_RESEARCH" and record["source_sha256"] == sources[name]["candidate_sha256"] and
             record["warnings"] == 0 and all(record[key] is True for key in
             ("strict_warning_check", "synchronous_elaboration", "independent_kernel")), "strict accepted module: " + name)
        original_reports.extend(named_reports(files[slug + "-compile.stdout"], module_path(name),
                                              inventories[name]["original_prints"], record["original_compile_axioms"]))
        targets = [{"name": full, "line": index + 3, "column": 0} for index, full in enumerate(audit_names[name])]
        generated_reports.extend(named_reports(files[slug + "-axioms.stdout"], "Audit_" + slug + ".lean", targets, record["axioms"]))
        base_object = "objects/" + module_path(name, ".olean")
        actual_objects = sorted(path for path in native_names if path == base_object or path.startswith(base_object + "."))
        need(base_object in actual_objects and [obj["path"] for obj in record["objects"]] == actual_objects,
             "all actual module objects and companions: " + name)
        for obj in record["objects"]:
            need(set(obj) == {"path", "bytes", "sha256"} and len(files[obj["path"]]) == obj["bytes"] and
                 obj["bytes"] > 0 and sha(files[obj["path"]]) == obj["sha256"], "actual native object bytes: " + obj["path"])
            objects.append(obj)
    need(len(generated_reports) == 265 and len(original_reports) == 84 and
         {obj["path"] for obj in objects} == native_names and len(objects) == len(native_names),
         "complete axiom and native-object inventories")

    review = {
        "session_id": SESSION, "reviewer": "/root/audit_swarm", "status": "AUTHENTICATED_FINITE_NUMERICAL_ASSEMBLY_SUPPORT",
        "source_commit": SOURCE_COMMIT, "baseline_commit": BASE, "run_id": RUN_ID, "job_id": JOB_ID,
        "run_attempt": RUN_ATTEMPT, "artifact_id": ARTIFACT_ID, "artifact_bytes": len(zip_bytes),
        "artifact_sha256": sha(zip_bytes), "ZIP_members_checked": len(files), "manifest_entries_checked": len(manifest_entries),
        "all_CRCs_and_actual_member_hashes_checked": True, "authenticator_sha256": sha(Path(__file__).read_bytes()),
        "harness_sha256": HARNESS_HASHES, "workflow_sha256": WORKFLOW_SHA256,
        "initial_source_review_sha256": SOURCE_REVIEW_SHA256,
        "exact_two_line_repair_review_sha256": SOURCE_REPAIR_REVIEW_SHA256,
        "raw_metadata_sha256": {name: sha(data) for name, data in metadata.items()},
        "sources": list(sources.values()), "independent_public_inventories": inventories,
        "unchanged_owned_public_signature_checks": signature_checks, "ten_independent_contracts_checked": True,
        "original_W96_reconstructed_without_executing_extractor": True,
        "original_W96_bytes": GENERATED_W96_BYTES, "original_W96_sha256": GENERATED_W96_SHA256,
        "extraction_command": extraction_receipt, "setup_and_proof_commands_checked": len(commands),
        "total_measured_commands_including_original_extraction": len(commands) + 1,
        "strict_compile_commands": 35, "independent_target_kernel_replays": 35,
        "generated_public_axiom_reports_checked": len(generated_reports),
        "original_compile_axiom_reports_checked": len(original_reports),
        "generated_reports": generated_reports, "original_reports": original_reports,
        "recorded_hosted_runtime_pins": runtime, "recorded_hosted_release_archive": archive_receipt,
        "commands": command_summary, "native_objects_hashed_from_original_ZIP": objects,
        "native_primary_objects_checked": 35, "native_object_files_including_companions": len(objects),
        "member_hashes": [{"path": name, "bytes": len(files[name]), "sha256": sha(files[name]),
                           "kind": "native_object" if name in native_names else "text"} for name in sorted(files)],
        "local_Lean_execution": False, "local_kernel_replay": False, "native_objects_extracted": False,
        "registered_H2_proved": False, "root_proved": False, "stock_verdict": None,
        "finite_c022_numerical_test_proved_in_hosted_run": True, "isolation_estimate_claimed": False,
        "scope": SCOPE,
        "boundary": "Offline authentication of recorded hosted verification for finite actual-code numerical collision test and restricted/full horizon counts. No new Lean execution, full Mathlib import-closure kernel replay, isolation estimate, registered H2/root proof, or stock-checker acceptance.",
    }
    output = packet / "independent-verification-review.json"
    need(not output.is_symlink(), "review output must not be a symlink")
    output.write_text(json.dumps(review, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: review[key] for key in
                      ("status", "source_commit", "run_id", "job_id", "artifact_id", "artifact_sha256", "ZIP_members_checked",
                       "setup_and_proof_commands_checked", "total_measured_commands_including_original_extraction",
                       "generated_public_axiom_reports_checked", "original_compile_axiom_reports_checked",
                       "independent_target_kernel_replays", "native_object_files_including_companions",
                       "registered_H2_proved", "root_proved", "stock_verdict", "local_Lean_execution")}, indent=2))


if __name__ == "__main__":
    need(__debug__, "optimized Python is not supported")
    main()
