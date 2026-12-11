#!/usr/bin/env python3
"""Authenticate a received Sun application/strengthening artifact offline.

This checks the recorded native execution and actual archived bytes. It does
not execute Lean again, run the registered stock checker, or prove the root.
Session: sess-20261211-2258-08fc.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile


SESSION = "sess-20261211-2258-08fc"
PACKET = "verification/pointwise-representability/session-08fc"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
BINARIES = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "lake": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}
PINS = {
    "mathlib": MATHLIB,
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
}
FLAGS = ["-j1", "-DwarningAsError=true", "-DElab.async=false",
         "-DmaxHeartbeats=4000000", "-DmaxRecDepth=4096", "--json"]
BINDERS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STRICT_APPLICATION = {
    "lemmas.SunThreeColumnsA639", "lemmas.SunShiftedSupplyA639",
    "lemmas.SunPrimeTableTransportA639", "lemmas.SunColumnResidualsA639",
    "lemmas.SunFinitePrimeResidualsA639", "lemmas.SunCoreSurvivorsA639",
    "lemmas.SunFullPeriodA639", "lemmas.SunSharpResidualA639",
    "lemmas.SunSuppliedWindowsA639", "lemmas.SunProductNormA62e",
    "lemmas.SunProductApplication08fc",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def raw_digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    require(bool(name) and bool(p.parts) and not p.is_absolute() and "\\" not in name
            and "\0" not in name and all(x not in ("", ".", "..") for x in p.parts)
            and p.as_posix() == name, "unsafe/noncanonical archive path: " + repr(name))
    return p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", required=True, type=Path)
    parser.add_argument("--sha256", required=True, help="GitHub API artifact digest")
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--run-commit", required=True)
    parser.add_argument("--checkpoint", required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--source-count", required=True, type=int)
    parser.add_argument("--audit-count", required=True, type=int)
    parser.add_argument("--destination", required=True, type=Path,
                        help="new, nonexistent extraction directory")
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    args = parser.parse_args()
    expected_zip = args.sha256.removeprefix("sha256:")
    require(re.fullmatch(r"[0-9a-f]{64}", expected_zip), "invalid API SHA256")
    require(re.fullmatch(r"[0-9a-f]{64}", args.request_sha256), "invalid request SHA256")
    require(all(re.fullmatch(r"[0-9a-f]{40}", s) for s in
                (args.run_commit, args.checkpoint)), "invalid commit/checkpoint")
    require(args.run_id.isdecimal(), "invalid expected run ID")
    require(digest(args.zip) == expected_zip, "original ZIP differs from API digest")
    root = args.destination.resolve()
    require(not root.exists(), "destination already exists; refusing to overwrite")
    root.mkdir(parents=True)
    members = set()
    with zipfile.ZipFile(args.zip) as archive:
        seen = set()
        for item in archive.infolist():
            name = item.filename.removesuffix("/") if item.is_dir() else item.filename
            relative = safe_name(name)
            require(name not in seen, "duplicate ZIP member: " + name)
            seen.add(name)
            mode = item.external_attr >> 16
            require(not stat.S_ISLNK(mode) and not (item.flag_bits & 1),
                    "symlink/encrypted ZIP member: " + name)
            require(stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR),
                    "special ZIP member: " + name)
            path = root.joinpath(*relative.parts)
            if item.is_dir():
                path.mkdir(parents=True, exist_ok=True)
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(item) as source, path.open("xb") as output:
                shutil.copyfileobj(source, output, 1024 * 1024)
            require(path.stat().st_size == item.file_size, "ZIP length mismatch: " + name)
            members.add(name)  # Reading through EOF above also validates every CRC.
    hashes = {name: digest(root / name) for name in members}
    sums = {}
    for line in (root / "SHA256SUMS").read_text().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match, "malformed SHA256SUMS line")
        name = safe_name(match[2]).as_posix()
        require(name not in sums, "duplicate SHA256SUMS member")
        sums[name] = match[1]
    require(set(sums) == members - {"SHA256SUMS"}, "SHA256SUMS coverage mismatch")
    require(all(hashes[name] == sha for name, sha in sums.items()), "member digest mismatch")

    def read(name):
        return (root / safe_name(name)).read_bytes()

    def parsed(name):
        return json.loads(read(name))

    git_cache = {}

    def git_bytes(commit, path):
        safe_name(path)
        key = (commit, path)
        if key not in git_cache:
            proc = subprocess.run(["git", "show", commit + ":" + path], cwd=args.repo,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            require(proc.returncode == 0, "required immutable Git input unavailable: " + str(key))
            git_cache[key] = proc.stdout
        return git_cache[key]

    r, q = parsed("receipt.json"), parsed("request.json")
    require(r["state"] == "accepted", "raw receipt is not accepted")
    require(r["kind"] in {"sun_product_application", "sun_product_strengthening"}, "unexpected helper kind")
    application = r["kind"] == "sun_product_application"
    packet = PACKET if application else PACKET + "/strengthening"
    contract_module = "SunProductApplication08fcContract" if application else "SunProductStrengthening08fcContract"
    audit_module = "SunProductApplication08fcAudit" if application else "SunProductStrengthening08fcAudit"
    require(r["session"] == q["session"] == SESSION, "session identity differs")
    require(all(r[k] is False for k in
                ("official_checker_run", "registered_problem_solved", "external_verifier")), "scope overclaim")
    require(q["registered_problem_solved"] is False, "request claims root solved")
    require(r["source_commit"] == args.run_commit and
            r["source_checkpoint"] == q["source_checkpoint"] == args.checkpoint, "source pins differ")
    require(r["run_url"] == "https://github.com/tharunekam/math-work/actions/runs/" + args.run_id,
            "receipt run URL differs")
    require(hashes["request.json"] == r["request_sha256"] == args.request_sha256, "request SHA differs")
    require(read("request.json") == read("committed-request.stdout") ==
            git_bytes(args.run_commit, packet + "/request.json"), "committed request bytes differ")
    raw_harness = read("committed-harness.stdout")
    require(raw_harness == git_bytes(args.run_commit, packet + "/runner.py"), "committed harness differs")
    require(raw_digest(raw_harness) == r["harness_sha256"] and blob(raw_harness) == r["harness_git_blob"],
            "harness identities differ")
    require(r["input_bindings"] == q["inputs"], "input manifest differs")
    for i, (path, identity) in enumerate(sorted(q["inputs"].items()), 1):
        raw = read("committed-input-" + str(i) + ".stdout")
        require(raw == git_bytes(args.run_commit, path), "input bytes differ: " + path)
        require(identity == {"sha256": raw_digest(raw), "git_blob": blob(raw)}, "input hashes differ: " + path)

    runtime = r["runtime"]
    require(q["formal"] == runtime["formal"] == FORMAL and
            q["mathlib"] == runtime["mathlib"] == MATHLIB, "formal/Mathlib pins differ")
    require(runtime["lean_release_sha256"] == RELEASE and runtime["manifest_sha256"] == MANIFEST,
            "release/manifest pins differ")
    require(runtime["package_pins"] == PINS, "dependency pins differ")
    version = read("lean-version.stdout").decode().strip()
    require(version == runtime["lean_version"] and "version 4.33.1," in version and
            LEAN_COMMIT in version and "x86_64-unknown-linux-gnu" in version, "Lean version differs")
    require(read("lean-version.txt").decode().strip() == version, "setup/compiler version differs")
    require(read("formal-commit.stdout").decode().strip() == FORMAL, "formal command output differs")
    require(read("source-commit.stdout").decode().strip() == args.run_commit, "source command output differs")
    require(read("source-tree.stdout").decode().strip() == r["source_tree"], "source tree output differs")
    tree = subprocess.run(["git", "rev-parse", args.run_commit + "^{tree}"], cwd=args.repo,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout.decode().strip()
    require(tree == r["source_tree"], "actual Git tree differs")
    for name, revision in PINS.items():
        require(read("package-" + name + ".stdout").decode().strip() == revision and
                read("package-clean-" + name + ".stdout") == b"", "dependency source check differs: " + name)
    native = {}
    for line in read("native-binaries.sha256").decode().splitlines():
        sha, path = line.split("  ", 1)
        name = PurePosixPath(path).name
        require(name not in native, "duplicate native binary report")
        native[name] = sha
    require(native == BINARIES and runtime["lean_binary_sha256"] == BINARIES["lean"] and
            runtime["leanchecker_binary_sha256"] == BINARIES["leanchecker"], "native binary hashes differ")
    require(read("mathlib-cache.exit").strip() == b"0", "Mathlib cache setup failed")
    archive_check = read("toolchain-archive-check.log").decode().strip()
    require(archive_check.endswith("lean-4.33.1-linux.tar.zst: OK") and
            len(archive_check.splitlines()) == 1, "release archive validation absent")

    commands, streams = {}, set()
    for command in r["commands"]:
        require(command["exit_code"] == 0, "nonzero recorded command")
        label = command["stdout"].removesuffix(".stdout")
        require(command["stdout"] == label + ".stdout" and command["stderr"] == label + ".stderr"
                and label not in commands, "duplicate/noncanonical command label")
        commands[label] = command
        for field in ("stdout", "stderr"):
            name = command[field]
            require(name not in streams and hashes.get(name) == command[field + "_sha256"],
                    "raw command stream mismatch: " + name)
            streams.add(name)
    require(r["compiler_flags"] == FLAGS, "compiler flags differ")
    binder_key = "application_additional_flags" if application else "strict_binder_flags"
    require(r[binder_key] == BINDERS, "strict binder flags differ")
    project = PurePosixPath(commands["exact-contract-compile"]["cwd"])
    lean_binary = commands["lean-version"]["command"][0]
    require(PurePosixPath(lean_binary).name == "lean", "compiler executable differs")

    def compile_messages(label, staged, strict):
        c = commands[label]
        obj = str(project / PurePosixPath(staged).with_suffix(".olean"))
        expected = [lean_binary, *FLAGS, *(BINDERS if strict else []), "--root=.", "-o", obj, staged]
        require(c["command"] == expected and c["cwd"] == str(project), "compiler invocation differs: " + label)
        require(read(c["stderr"]) == b"", "compiler stderr is not empty: " + label)
        messages = [json.loads(line) for line in read(c["stdout"]).splitlines() if line.strip()]
        require(all(m.get("severity") == "information" for m in messages), "source diagnostic is not informational")
        return messages

    require(len(r["sources"]) == len(q["sources"]) == args.source_count, "source count differs")
    require(r["original_source_count"] == (48 if application else 3), "original source count differs")
    all_public, modules, inline_seen = [], set(), {}
    expected_objects = set()
    for i, (s, expected) in enumerate(zip(r["sources"], q["sources"]), 1):
        require(all(s[k] == value for k, value in expected.items()), "source manifest item differs")
        require(s["state"] == "accepted_in_fresh_contract_closure" and s["compile"] == "passed", "source not accepted")
        require(s["module"] not in modules, "duplicate source module")
        modules.add(s["module"])
        staged = s["module"].replace(".", "/") + ".lean"
        require(s["staged_path"] == staged, "module staging differs")
        raw = read("project/" + staged)
        require(raw_digest(raw) == s["sha256"] and blob(raw) == s["git_blob"] and len(raw) == s["bytes"],
                "staged source identity differs: " + staged)
        require(raw == read("committed-source-" + str(i) + ".stdout") ==
                git_bytes(args.run_commit, s["path"]) == git_bytes(args.checkpoint, s["path"]),
                "source bytes differ across checkpoint/run/artifact: " + staged)
        notes = compile_messages("compile-" + str(i), staged,
                                 not application or s["module"] in STRICT_APPLICATION)
        for note in notes:
            line = note["pos"]["line"]
            require(note["fileName"] == staged and note["pos"]["column"] == 0, "inline diagnostic position differs")
            declaration = raw.decode().splitlines()[line - 1]
            require(declaration.startswith("#print axioms "), "unexpected inline diagnostic")
            short = declaration.removeprefix("#print axioms ").strip()
            name = short if "." in short else s["namespace"] + "." + short
            report = " ".join(note["data"].split())
            if short != name and report.startswith("'" + short + "' "):
                report = "'" + name + "'" + report[len(short) + 2:]
            key = s["module"] + ":" + str(line)
            require(key not in inline_seen, "duplicate inline axiom report")
            inline_seen[key] = {"name": name, "report": report}
        for path, sha in s["objects"].items():
            require(hashes.get("project/" + path) == sha, "source object differs: " + path)
            expected_objects.add(path)
        require(str(PurePosixPath(staged).with_suffix(".olean")) in s["objects"], "source object absent")
        all_public.extend(s["public_theorems"])
    graph = {s["module"]: s["imports"] for s in q["sources"]}
    pending = ["lemmas.SunProductApplication08fc"] if application else [
        "lemmas.SunSpacedProduct08fc", "lemmas.SunRowNorm08fc", "lemmas.SunExclusivePrimes08fc"]
    reachable = set()
    while pending:
        item = pending.pop()
        if item in graph and item not in reachable:
            reachable.add(item)
            pending.extend(graph[item])
    require(reachable == modules and r["reachable_source_modules"] == sorted(modules), "source closure incomplete")

    contract = r["contract"]
    require(contract["module"] == contract_module and contract["state"] == "accepted", "contract state differs")
    contract_path = contract_module + ".lean"
    require(hashes["project/" + contract_path] == q["contract_sha256"] == contract["source_sha256"],
            "contract source differs")
    require(hashes["project/" + contract_module + ".olean"] == contract["olean_sha256"], "contract object differs")
    require(compile_messages("exact-contract-compile", contract_path, True) == [], "contract diagnostic present")
    names = all_public + contract["theorems"]
    require(len(names) == len(set(names)) == args.audit_count and
            names == q["audit_names"] == r["audit_names"] == list(r["named_axioms"]), "audit census differs")
    require(len(contract["theorems"]) == (11 if application else 16), "contract census differs")
    title = "# Named type and axiom reports for the " + (
        "complete Sun product application" if application else "Sun product strengthening")
    audit_lines = ["prelude", "import " + contract_module, "", "/-!", title, "-/", ""]
    positions = {}
    for name in names:
        audit_lines.append("#check @_root_." + name)
        type_line = len(audit_lines)
        audit_lines.append("#print axioms _root_." + name)
        positions[name] = (type_line, len(audit_lines))
    audit_path = audit_module + ".lean"
    require(read("project/" + audit_path) == ("\n".join(audit_lines) + "\n").encode(), "audit source differs")
    messages = compile_messages("named-theorem-audit", audit_path, True)
    require(len(messages) == 2 * args.audit_count, "raw audit message count differs")
    reports = {}
    for message in messages:
        line = message["pos"]["line"]
        require(message["fileName"] == audit_path and message["pos"]["column"] == 0
                and line not in reports, "audit position mismatch/duplicate")
        reports[line] = message["data"]
    for name, (type_line, axiom_line) in positions.items():
        type_report, axiom_report = reports[type_line], reports[axiom_line].strip()
        require(type_report.split(" :", 1)[0].lstrip("@") == name, "raw type report names another declaration")
        if axiom_report == "'" + name + "' does not depend on any axioms":
            axioms = set()
        else:
            match = re.fullmatch(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]", axiom_report)
            require(match, "unrecognized raw axiom report: " + name)
            axioms = {s.strip() for s in match[1].split(",") if s.strip()}
        require(axioms <= ALLOWED, "unapproved axiom: " + name)
        require(r["named_axioms"][name] == {"axioms": sorted(axioms), "report": axiom_report,
                                            "type": type_report}, "raw audit/receipt mismatch: " + name)
    if application:
        require(len(inline_seen) == 24 and inline_seen == r["inline_reports"], "inline census differs")
        require(all(v["report"] == " ".join(r["named_axioms"][v["name"]]["report"].split())
                    for v in inline_seen.values()), "inline/final axioms disagree")
    else:
        require(not inline_seen, "unexpected strengthening source output")
    recorded_objects = r["compiled_objects"]
    actual_objects = {name.removeprefix("project/") for name in members if name.startswith("project/")
                      and (".olean" in PurePosixPath(name).name or PurePosixPath(name).suffix in (".ilean", ".ir"))}
    require(set(recorded_objects) == actual_objects and expected_objects <= actual_objects,
            "compiled object census differs")
    require(all(hashes["project/" + path] == sha for path, sha in recorded_objects.items()), "compiled object digest differs")
    fresh = commands["complete-closure-fresh-kernel"]
    require(r["commands"][-1] == fresh and fresh["cwd"] == str(project) and
            fresh["command"] == [str(PurePosixPath(lean_binary).with_name("leanchecker")),
                                  "--fresh", "--verbose", contract_module], "fresh kernel invocation differs")
    marker = ("replaying " + contract_module + " with --fresh").encode()
    with (root / fresh["stdout"]).open("rb") as stream:
        require(any(marker in line for line in stream), "complete fresh contract replay marker absent")
    expected_compile_labels = {"compile-" + str(i) for i in range(1, args.source_count + 1)}
    require({k for k in commands if k.startswith("compile-")} == expected_compile_labels,
            "source compile command census differs")
    report = {
        "state": "authenticated_recorded_helper_acceptance", "session": SESSION,
        "kind": r["kind"], "run_url": r["run_url"], "run_commit": args.run_commit,
        "source_checkpoint": args.checkpoint, "request_sha256": args.request_sha256,
        "artifact_sha256": expected_zip, "artifact_bytes": args.zip.stat().st_size,
        "receipt_sha256": hashes["receipt.json"], "archive_members": len(members),
        "manifest_entries": len(sums), "all_zip_crcs_validated": True,
        "successful_recorded_commands": len(commands), "rehash_checked_streams": len(streams),
        "source_modules": args.source_count, "public_theorems": len(all_public),
        "exact_contracts": len(contract["theorems"]), "named_type_axiom_pairs": len(names),
        "compiled_objects_rehashed": len(actual_objects), "runtime_pins_checked": True,
        "source_bytes_match_checkpoint_and_event_git": True,
        "fresh_kernel_module": contract_module, "fresh_kernel_exit_code": fresh["exit_code"],
        "fresh_kernel_seconds": fresh["seconds"],
        "new_lean_execution": False, "official_stock_checker_acceptance": False,
        "registered_problem_solved": False,
        "limitation": "Offline authentication of this recorded helper compilation, exact contracts, standard-only axiom audits and fresh kernel replay. No registered/root acceptance is inferred.",
        "authenticator_sha256": digest(Path(__file__)),
    }
    output = root / "independent-authentication.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"state": report["state"], "sources": args.source_count,
                      "audits": args.audit_count, "commands": len(commands),
                      "output": str(output), "root_solved": False}))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(json.dumps({"state": "authentication_failed", "error": type(error).__name__,
                          "message": str(error)}), file=sys.stderr)
        sys.exit(1)
