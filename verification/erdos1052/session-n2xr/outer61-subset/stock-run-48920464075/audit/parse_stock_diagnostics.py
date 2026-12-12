#!/usr/bin/env python3
"""Read one authenticated stock-check artifact; emit source-bound diagnostic JSON.

This utility never executes trace text, imports checker code, edits the artifact,
or decides whether a proof is accepted. The official verdict is copied as data.
Its JSON output goes to stdout; redirect it outside the input archive to save it.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import re
import shlex
import sys


class ArtifactError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ArtifactError(message)


def digest(data):
    if isinstance(data, str):
        data = data.encode("utf-8", "surrogateescape")
    return hashlib.sha256(data).hexdigest()


def assignment_values(trace, name, before=None, after=0):
    """Decode Bash xtrace assignment words as data, including '\\'' quoting.

    shlex performs lexical unquoting only. It does not run shell expansions or
    commands. A capture's character positions refer to the original trace.
    """
    stop = len(trace) if before is None else before
    pattern = re.compile(r"^\+ " + re.escape(name) + r"=", re.M)
    values = []
    for match in pattern.finditer(trace, after, stop):
        start = match.end()
        if start == len(trace) or trace[start] in "\r\n":
            value, end = "", start
        else:
            # --json output is escaped NDJSON; stock Bash uses ordinary quoted
            # words. Reject ANSI-C trace quoting rather than misdecode it.
            require(not trace.startswith("$'", start),
                    f"Unsupported ANSI-C xtrace quoting for {name}")
            stream = io.StringIO(trace[start:])
            lexer = shlex.shlex(stream, posix=True)
            lexer.whitespace_split = True
            lexer.commenters = ""
            try:
                value = lexer.get_token()
            except ValueError as exc:
                raise ArtifactError(f"Unterminated xtrace assignment {name}") from exc
            require(value is not None, f"Missing xtrace value for {name}")
            end = start + stream.tell()
        values.append({"value": value, "start": match.start(),
                       "value_start": start, "end": end})
    return values


def last_assignment(trace, name, before=None, after=0, required=True):
    values = assignment_values(trace, name, before, after)
    if not values:
        require(not required, f"Missing xtrace assignment: {name}")
        return None
    return values[-1]["value"]


def extract_capture(trace):
    captures = assignment_values(trace, "MSGS")
    require(len(captures) == 1,
            f"Expected exactly one MSGS assignment, found {len(captures)}")
    capture = captures[0]
    following = trace[capture["end"]:].lstrip(" \t\r\n")
    rc = re.match(r"\+ RC=(\d+)(?:\r?\n|$)", following)
    require(rc is not None, "MSGS assignment is not followed by its Lean RC")
    capture["lean_exit_code"] = int(rc.group(1))
    return capture


def source_position(message, position, source_lines, sub, after, added, audit_line):
    pos = message.get(position)
    if not isinstance(pos, dict) or not isinstance(pos.get("line"), int):
        return None
    line = pos["line"]
    result = {"generated_line": line, "column": pos.get("column"),
              "source_line": None, "region": "other_file"}
    if message.get("fileName") != sub:
        return result
    if line >= audit_line - 2:
        result["region"] = "appended_audit"
        return result
    if added and after < line < after + added:
        result["region"] = "inserted_guard"
        return result
    # This is the stock checker's exact submitted-line correction condition.
    mapped = line - added if added and line >= after + added else line
    result["region"] = "submission" if 1 <= mapped <= len(source_lines) else "outside_submission"
    result["source_line"] = mapped if result["region"] == "submission" else None
    return result


def inspect_audit(records, sub, nonce, theorem, audit_line, guard):
    """Preserve audit evidence without replacing the official checker's verdict."""
    def at(message, line):
        pos = message.get("pos")
        return (message.get("fileName") == sub
                and message.get("severity") == "information"
                and not message.get("caption")
                and isinstance(pos, dict) and pos.get("line") == line
                and pos.get("column") == 0)

    shaped = re.compile(r"depends? on (any )?axioms")
    guard_indices, nonce_indices, shaped_indices, related = [], [], [], []
    for index, record in enumerate(records):
        message = record.get("message") or {}
        text = message.get("data", record["raw_line"])
        if not isinstance(text, str):
            continue
        if text == "OMA guard: ok" and at(message, audit_line - 2):
            guard_indices.append(index)
        if text == nonce and at(message, audit_line - 1):
            nonce_indices.append(index)
        if shaped.search(text):
            shaped_indices.append(index)
        if "OMA guard" in text or nonce in text or shaped.search(text):
            related.append(index)

    after_nonce = ([index for index in shaped_indices if index > nonce_indices[0]]
                   if len(nonce_indices) == 1 else [])
    axioms, report_index, report_shape = None, None, "absent_or_ambiguous"
    if len(after_nonce) == 1:
        index = after_nonce[0]
        message = records[index].get("message") or {}
        if at(message, audit_line):
            text = message.get("data", "").rstrip()
            quoted = re.escape("'" + theorem + "'")
            if re.fullmatch(quoted + r" does not depend on any axioms", text):
                axioms, report_index, report_shape = [], index, "no_axioms"
            else:
                match = re.fullmatch(quoted + r" depends on axioms: \[([^\]]*)\]", text)
                if match:
                    axioms = sorted({a.strip() for a in match.group(1).replace("\n", " ").split(",") if a.strip()})
                    report_index, report_shape = index, "axiom_list"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    return {
        "expected_generated_lines": {"guard": audit_line - 2,
                                     "nonce": audit_line - 1, "axioms": audit_line},
        "guard_requested": bool(guard),
        "position_bound_guard_indices": guard_indices,
        "position_bound_nonce_indices": nonce_indices,
        "all_axiom_shaped_indices": shaped_indices,
        "report_shaped_indices_after_unique_nonce": after_nonce,
        "position_bound_axiom_report_index": report_index,
        "report_shape": report_shape, "reported_axioms": axioms,
        "reported_axioms_outside_stock_allowlist": None if axioms is None else sorted(set(axioms) - allowed),
        "all_related_record_indices": related,
        "note": "Observations only. The unchanged stock checker's verdict remains authoritative.",
    }


def parse_artifact(root, expected_source_sha256, command_name=None):
    root = Path(root).resolve()
    require(root.is_dir(), "Artifact archive directory does not exist")
    cache = {}

    def read(name):
        require(re.fullmatch(r"[A-Za-z0-9_.-]+", name), "Unsafe artifact filename")
        if name not in cache:
            cache[name] = (root / name).read_bytes()
        return cache[name]

    def obj(name):
        return json.loads(read(name))

    manifest = obj("candidate-manifest.json")
    receipt = obj("receipt.json")
    commands = obj("commands.json")
    sums = obj("SHA256SUMS.json")
    sum_entries = {row["path"]: row for row in sums}
    require(len(sum_entries) == len(sums), "Duplicate SHA256SUMS paths")

    available = [record for record in commands
                 if re.fullmatch(r"stock-check(?:-[A-Za-z0-9_-]+)?", record.get("name", ""))]
    if command_name:
        available = [record for record in available if record["name"] == command_name]
    require(available, "No requested stock-check command record")
    command = available[-1]
    name = command["name"]
    trace_name = name + ".stderr"
    trace_bytes = read(trace_name)
    trace = trace_bytes.decode("utf-8", "surrogateescape")
    source = read("submission.lean")
    source_text = source.decode("utf-8", "surrogateescape")
    source_sha = digest(source)
    blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    require(source_sha == expected_source_sha256, "External candidate SHA-256 pin mismatch")
    require(source_sha == manifest["candidate_sha256"] == receipt["source_sha256"],
            "Candidate manifest/receipt SHA-256 mismatch")
    require(len(source) == manifest["candidate_bytes"] == receipt["source_bytes"],
            "Candidate manifest/receipt byte count mismatch")
    require(blob == manifest["candidate_git_blob"] == receipt["proof_blob"],
            "Candidate manifest/receipt Git blob mismatch")
    require(digest(trace_bytes) == command["stderr_sha256"], "Command stderr hash mismatch")
    require(commands == receipt["commands"], "Standalone and receipt command records disagree")
    require(command["exit_code"] == receipt["exit_code"],
            "Selected command is not the receipt's final checker result")
    verdict = obj("verdict.json")
    require(verdict == receipt["verdict"], "Standalone and receipt verdicts disagree")

    capture = extract_capture(trace)
    before = capture["start"]
    inserted = last_assignment(trace, "INSERTED", before)
    require(re.fullmatch(r"\d+ \d+", inserted), "Malformed guard insertion offset")
    after, added = map(int, inserted.split())
    sub = last_assignment(trace, "SUB", before)
    nonce = last_assignment(trace, "NONCE", before)
    theorem = last_assignment(trace, "THM", before)
    guard = last_assignment(trace, "GUARD", before)
    audit_line = int(last_assignment(trace, "AUDIT_LINE", before))
    file = last_assignment(trace, "FILE", before)
    require(file == "proofs/" + manifest["target"] + ".lean", "Trace file is not the manifest target")
    require(theorem == verdict["theorem"], "Trace theorem differs from official verdict")

    source_lines = source_text.splitlines()
    records, severity, kinds = [], Counter(), Counter()
    for payload_line, raw_line_with_ending in enumerate(capture["value"].splitlines(keepends=True), 1):
        raw_line = raw_line_with_ending.rstrip("\r\n")
        record = {"index": len(records), "payload_line": payload_line,
                  "raw_line": raw_line, "raw_line_with_ending": raw_line_with_ending}
        try:
            message = json.loads(raw_line)
        except (ValueError, TypeError):
            message = None
        if isinstance(message, dict) and isinstance(message.get("data"), str):
            record["message"] = message  # original fields and positions are preserved
            severity[message.get("severity", "missing")] += 1
            kinds[message.get("kind", "missing")] += 1
            record["source_pos"] = source_position(message, "pos", source_lines, sub, after, added, audit_line)
            record["source_end_pos"] = source_position(message, "endPos", source_lines, sub, after, added, audit_line)
            mapped = (record["source_pos"] or {}).get("source_line")
            record["source_line_text"] = source_lines[mapped - 1] if mapped else None
        else:
            record["message"] = None
        records.append(record)

    # Verify only files this parser consumed. Do not follow arbitrary sum paths.
    verified = []
    for filename, data in cache.items():
        if filename == "SHA256SUMS.json":
            continue
        require(filename in sum_entries, f"Missing SHA256SUMS entry: {filename}")
        row = sum_entries[filename]
        require(len(data) == row["bytes"] and digest(data) == row["sha256"],
                f"Artifact checksum mismatch: {filename}")
        verified.append(filename)

    error_indices = [r["index"] for r in records if (r.get("message") or {}).get("severity") == "error"]
    error_lines = sorted({records[i]["source_pos"]["source_line"] for i in error_indices
                          if records[i].get("source_pos") and records[i]["source_pos"].get("source_line")})
    max_error_stop = [r["index"] for r in records
                      if "maximum number of errors" in (r.get("message") or {}).get("data", "")]
    formatted_logs = assignment_values(trace, "LOG", after=capture["end"])
    formatted_log = formatted_logs[-1]["value"] if formatted_logs else None
    report = {
        "format": "source-bound-stock-lean-diagnostics-v1",
        "read_only": True,
        "bindings": {
            "artifact_root": str(root), "candidate_sha256": source_sha,
            "candidate_bytes": len(source), "candidate_git_blob": blob,
            "external_source_pin_verified": True, "trace_file": trace_name,
            "trace_sha256": digest(trace_bytes), "command_name": name,
            "manifest_sha256": digest(read("candidate-manifest.json")),
            "receipt_sha256": digest(read("receipt.json")),
            "sha256sums_sha256": digest(read("SHA256SUMS.json")),
            "checksum_verified_files": sorted(verified),
            "note": "Internal artifact and explicit source-pin bindings; external artifact provenance is supplied by the caller.",
        },
        "trace_metadata": {
            "generated_file": sub, "submitted_file": file, "theorem": theorem,
            "guard_command": guard, "nonce": nonce, "audit_line": audit_line,
            "guard_insertion_after_line": after, "guard_inserted_lines": added,
            "source_line_mapping_threshold": after + added,
            "lean_exit_code": capture["lean_exit_code"], "checker_exit_code": receipt["exit_code"],
            "stock_axiom_scan_result": last_assignment(trace, "AX", after=capture["end"], required=False),
            "capture_start_trace_line": trace[:capture["start"]].count("\n") + 1,
            "capture_end_trace_line": trace[:capture["end"]].count("\n") + 1,
            "raw_messages_sha256": digest(capture["value"]),
        },
        "summary": {
            "message_count": sum(severity.values()), "severity_counts": dict(severity),
            "kind_counts": dict(kinds), "raw_record_count": len(records),
            "unparsed_record_count": sum(r["message"] is None for r in records),
            "error_record_indices": error_indices, "source_error_lines": error_lines,
            "max_errors_stop_record_indices": max_error_stop,
            "last_source_error_line": max(error_lines, default=None),
            "capture_count": 1,
            "counting_rule": "Only the single MSGS assignment. Repeated printf arguments, formatted LOG text and verdict excerpts are not counted.",
        },
        "audit_observations": inspect_audit(records, sub, nonce, theorem, audit_line, guard),
        "official_verdict": verdict,
        "raw_messages_text": capture["value"],
        "stock_formatted_log": formatted_log,
        "records": records,
    }
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--expected-source-sha256", required=True)
    parser.add_argument("--command-name", help="Defaults to the final stock-check command, including a prebuild retry")
    parser.add_argument("--summary-only", action="store_true")
    args = parser.parse_args()
    require(re.fullmatch(r"[0-9a-f]{64}", args.expected_source_sha256), "Invalid expected source SHA-256")
    report = parse_artifact(args.archive, args.expected_source_sha256, args.command_name)
    if args.summary_only:
        report = {k: v for k, v in report.items()
                  if k not in {"records", "raw_messages_text", "stock_formatted_log"}}
    json.dump(report, sys.stdout, ensure_ascii=True, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    try:
        main()
    except (ArtifactError, KeyError, OSError, ValueError) as exc:
        sys.stderr.write(f"stock diagnostic parser: {exc}\n")
        sys.exit(2)
