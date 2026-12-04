#!/usr/bin/env python3
"""Bounded ordinary Lean checks of exact research lemmas, never official acceptance."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import sys

from receipt_core import checked_file, digest, git, invoke, read_json, require, runtime_snapshot, write_json


def inspect_messages(path, filename, theorem, nonce, marker_line, audit_line):
    messages, rendered = [], []
    for line in path.read_text(errors="replace").splitlines():
        try:
            item = json.loads(line)
        except ValueError:
            rendered.append(line)
            continue
        if not isinstance(item, dict):
            rendered.append(line)
            continue
        messages.append(item)
        pos = item.get("pos", {})
        rendered.append(f"{item.get('fileName', filename)}:{pos.get('line', '?')}:"
                        f"{pos.get('column', '?')}: {item.get('severity', 'message')}: "
                        f"{item.get('data', item)}")

    def at(item, line):
        return (item.get("fileName") == filename and item.get("severity") == "information"
                and not item.get("caption") and item.get("pos") == {"line": line, "column": 0})

    marks = [i for i, item in enumerate(messages) if item.get("data") == nonce and at(item, marker_line)]
    require(len(marks) == 1, "missing unique positional development audit marker")
    reports = [item for item in messages[marks[0] + 1:]
               if re.search(r"depends? on (any )?axioms", str(item.get("data", "")))]
    require(len(reports) == 1 and at(reports[0], audit_line), "missing positional helper axiom report")
    name = re.escape("'" + theorem + "'")
    report = reports[0]["data"].strip()
    if re.fullmatch(name + r" does not depend on any axioms", report):
        axioms = []
    else:
        match = re.fullmatch(name + r" depends on axioms: \[([^\]]*)\]", report, re.S)
        require(match is not None, "unexpected helper axiom report")
        axioms = sorted({part.strip() for part in match.group(1).split(",") if part.strip()})
    require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, "forbidden helper axioms")
    require(not any(item.get("severity") == "error" for item in messages), "compiler reported errors")
    return axioms, rendered


def render_full_log(path):
    rows = []
    for line in path.read_text(errors="replace").splitlines():
        try:
            item = json.loads(line)
            pos = item.get("pos", {})
            rows.append(f"{item.get('fileName', '?')}:{pos.get('line', '?')}:"
                        f"{pos.get('column', '?')}: {item.get('severity', 'message')}: "
                        f"{item.get('data', item)}")
        except (ValueError, AttributeError):
            rows.append(line)
    return "\n".join(rows) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--packet", required=True)
    parser.add_argument("--only-helper", required=True)
    args = parser.parse_args()
    evidence, formal, results = [p.resolve() for p in (args.evidence, args.formal, args.results)]
    results.mkdir(exist_ok=False)
    status = {"schema_version": 2, "status": "infrastructure_fault", "research_only": True,
              "official_checked": False, "coverage_complete": False, "upstream_merged": False,
              "helpers": [], "github_run_id": os.environ.get("GITHUB_RUN_ID"),
              "github_sha": os.environ.get("GITHUB_SHA")}
    try:
        packet = evidence / args.packet
        require(packet.resolve().is_relative_to(evidence), "packet escapes evidence checkout")
        request = read_json(packet / "request.json")
        require(request["schema_version"] == 2 and request["research_only"] is True
                and request["official_checked"] is False, "not a development request")
        require(request["packet_path"] == args.packet, "unexpected packet location")
        require(request["maximum_per_file_timeout_seconds"] == 600, "development maximum cap changed")
        selected = [source for source in request["lean_inputs"] if source["name"] == args.only_helper]
        require(len(selected) == 1, "unknown or ambiguous selected helper")
        status["selected_helper"] = args.only_helper
        require(git(evidence, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "wrong evidence commit")
        require(git(formal, "rev-parse", "HEAD") == request["formal_commit"], "wrong formal checkout")
        for row in request["archived_inputs"]:
            checked_file(packet, row["path"], row)
            target = results / row["path"]
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / row["path"], target)
        for name in ("request.json", "run_development.py", "receipt_core.py"):
            shutil.copyfile(packet / name, results / name)
        shutil.copyfile(evidence / request["workflow_path"], results / "workflow.yml")
        require(digest((packet / "run_development.py").read_bytes()) == request["driver_sha256"],
                "development driver hash mismatch")
        require(digest((packet / "receipt_core.py").read_bytes()) == request["receipt_core_sha256"],
                "runtime verification helper hash mismatch")
        env = {key: value for key, value in os.environ.items()
               if not key.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and key not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        with (formal / "runtime.lock").open("w") as lock:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            require(not git(formal, "diff", "--name-only", "HEAD", "--"), "modified initial runtime")
            require(digest((formal / "lake-manifest.json").read_bytes())
                    == request["runtime"]["lake_manifest_sha256"], "initial lock mismatch")
            require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0,
                    "pinned cache setup failed")
            before = runtime_snapshot(formal, request)
            write_json(results / "runtime-before.json", before)
            require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0,
                    "Lean version query failed")
            version = (results / "lean-version.stdout.log").read_text().strip()
            require(request["runtime"]["lean_compiler_commit"] in version, "unexpected Lean compiler")
            require(invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0,
                    "Lean compiler location query failed")
            compiler = Path((results / "lean-location.stdout.log").read_text().strip())
            write_json(results / "compiler.json", {"version": version, "path": str(compiler),
                                                   "sha256": digest(compiler.read_bytes())})
            for source in selected:
                timeout = source["timeout_seconds"]
                require(type(timeout) is int and timeout in {180, 600}, "unexpected per-file development cap")
                row = {"source": source["path"], "source_sha256": source["sha256"],
                       "theorem": source["theorem"], "ordinary_lean_compiled": False,
                       "allowed_axioms_confirmed": False, "official_checked": False,
                       "timeout_seconds": timeout}
                sub = results / source["name"]
                sub.mkdir()
                name = source["module"] + ".lean"
                require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", name), "invalid development module")
                require(re.fullmatch(r"[A-Za-z0-9_.]+", source["theorem"]), "invalid helper theorem name")
                checked_file(packet, source["path"], source)
                original = (packet / source["path"]).read_bytes()
                prefix = original + (b"" if original.endswith(b"\n") else b"\n") + b"\n"
                nonce = "W11_DEVELOPMENT_" + os.urandom(16).hex()
                marker_line = prefix.count(b"\n") + 1
                audit_line = marker_line + 1
                compiled = prefix + (f'#print "{nonce}"\n#print axioms _root_.{source["theorem"]}\n').encode()
                (sub / "exact-compiler-input.lean").write_bytes(compiled)
                row.update(compiler_input_sha256=digest(compiled), marker_line=marker_line,
                           audit_line=audit_line, development_nonce=nonce)
                temporary = formal / name
                created = False
                try:
                    with temporary.open("xb") as output:
                        created = True
                        output.write(compiled)
                    rc = invoke(["lake", "env", "lean", "--json", name], formal, sub, "plain-lean", env, timeout)
                    row["exit_code"] = rc
                    row["timed_out"] = read_json(sub / "plain-lean.invocation.json")["timed_out"]
                    row["ordinary_lean_compiled"] = rc == 0
                    row["axioms"], _ = inspect_messages(sub / "plain-lean.stdout.log", name,
                        source["theorem"], nonce, marker_line, audit_line)
                    require(rc == 0, "ordinary Lean exited unsuccessfully")
                    row["allowed_axioms_confirmed"] = True
                except Exception as error:
                    row["error"] = str(error)
                finally:
                    if created:
                        temporary.unlink(missing_ok=True)
                    if (sub / "plain-lean.stdout.log").exists():
                        (sub / "compiler-full.log").write_text(render_full_log(sub / "plain-lean.stdout.log"))
                    write_json(sub / "development-result.json", row)
                    status["helpers"].append(row)
                require(runtime_snapshot(formal, request) == before, "runtime changed during helper compile")
            write_json(results / "runtime-after.json", runtime_snapshot(formal, request))
            for row in request["archived_inputs"]:
                checked_file(packet, row["path"], row)
            status["status"] = ("ordinary_helpers_compiled" if all(
                row["ordinary_lean_compiled"] and row["allowed_axioms_confirmed"] for row in status["helpers"])
                else "development_compile_incomplete")
    except Exception as error:
        status["error"] = str(error)
    finally:
        write_json(results / "development-result.json", status)
        (results / "SHA256SUMS").write_text("\n".join(
            digest(p.read_bytes()) + "  " + p.relative_to(results).as_posix()
            for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS") + "\n")
        print(json.dumps(status, sort_keys=True))
    return 0 if status["status"] == "ordinary_helpers_compiled" else 1


if __name__ == "__main__":
    sys.exit(main())
