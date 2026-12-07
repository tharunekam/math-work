"""Observe individual declaration axiom reports after the registered stock checker rejects."""

import argparse
from collections import Counter, defaultdict
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess


ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
NAME = re.compile(r"W863[A-Za-z0-9]+(?:\.[^\W\d][\w']*)+")
MARKER = "True.intro"
ROOT = Path(__file__).resolve().parent


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def write_json(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def load_assembler():
    spec = importlib.util.spec_from_file_location("bound_assembler", ROOT / "assemble_hodge_r2h2.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source_map(a, worker, receipt, raw):
    """Map exact assembled body lines after the assembler's line-preserving substitutions."""
    lines = raw.decode("utf-8").split("\n")
    mapping = {}
    first = 0
    for name in receipt["modules"]:
        path = f"{a.BASE}/{name}.lean"
        source = worker.read(path, receipt["worker_inputs"][path]["blob"])
        shorthand = a.NOTATION in source
        original = []
        for number, line in enumerate(source.splitlines(keepends=True), 1):
            if a.IMPORT.fullmatch(line) or (shorthand and line == a.NOTATION):
                continue
            line = line.removesuffix("\n").replace("/-!", "/-")
            if shorthand:
                line = line.replace("Δᵃ", "OMA.S_wp_hodge_conjecture.stdSimplex")
            original.append((number, line))
        while original and not original[0][1].strip():
            original.pop(0)
        while original and not original[-1][1].strip():
            original.pop()
        check(original, f"empty body {name}")
        body = [s for _, s in original]
        body[0] = body[0].lstrip()
        body[-1] = body[-1].rstrip()
        marker = "-- " + name
        start = lines.index(marker, first) + 1
        check(lines[start:start + len(body)] == body, f"source positions differ for {name}")
        for offset, (number, _) in enumerate(original):
            mapping[start + offset + 1] = [name, number]
        first = start + len(body)
    return mapping


def make_footer(prefix, modules, manifest):
    check(prefix.endswith(b"\n"), "assembled source lacks terminating LF")
    check(modules and len(modules) == len(set(modules)), "invalid assembly module order")
    names = []
    seen = set()
    for module in modules:
        declarations = manifest[module]
        check(isinstance(declarations, list) and declarations, "expected public declarations in " + module)
        for name in declarations:
            check(isinstance(name, str) and NAME.fullmatch(name) and name not in seen,
                  f"unsafe or duplicate declaration in {module}: {name!r}")
            seen.add(name)
            names.append((module, name))
    data = bytearray(prefix + b"\n")
    line = data.count(b"\n") + 1
    entries = []
    for owner, name in [*names, (None, MARKER)]:
        entries.append({"module": owner, "name": name, "line": line, "column": 0})
        data.extend(f"#print axioms {name}\n".encode("utf-8"))
        line += 1
    return bytes(data), entries


def axiom_list(data, name):
    if data == f"'{name}' does not depend on any axioms":
        return []
    match = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\[\]]+)\]", data)
    if not match:
        return None
    names = [s.strip() for s in match[1].split(",")]
    if any(not re.fullmatch(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*", s) for s in names):
        return None
    return names if len(names) == len(set(names)) else None


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        check(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def observe(source, generated, entries, mapping, stdout, stderr, status):
    """Accept only a single native information message at its appended command location."""
    problems = []
    if status not in (0, 1):
        problems.append(f"compiler exit {status}")
    if stderr:
        problems.append("unexpected stderr")
    if source.read_bytes() != generated:
        problems.append("generated file changed")
    if stdout and not stdout.endswith(b"\n"):
        problems.append("unterminated JSON line")
    at = defaultdict(list)
    messages = []
    conflicts = set()
    for number, raw in enumerate(stdout.split(b"\n")[:-1], 1):
        try:
            row = json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_keys)
            check(isinstance(row, dict) and isinstance(row["data"], str), "invalid data")
            check(row["severity"] in ("information", "warning", "error"), "unknown severity")
            check(isinstance(row["fileName"], str), "missing file")
            line, col = row["pos"]["line"], row["pos"]["column"]
            check(type(line) is int and line > 0 and type(col) is int and col >= 0, "invalid position")
        except (KeyError, TypeError, ValueError) as exc:
            problems.append(f"invalid native message at JSON line {number}: {exc}")
            continue
        original = None
        if row["fileName"] == str(source):
            if line >= entries[0]["line"]:
                at[line].append((number, col, row))
            else:
                if line in mapping:
                    original = {"module": mapping[line][0], "worker_line": mapping[line][1]}
                if row["severity"] == "error" and re.search(
                    r"already (?:been )?(?:declared|defined)|already exists|already contains",
                    row["data"], re.I
                ):
                    mentioned = [e["name"] for e in entries if re.search(
                        r"(?<![\w.])" + re.escape(e["name"]) + r"(?![\w.])", row["data"])]
                    if mentioned:
                        conflicts.update(mentioned)
                    else:
                        problems.append("unattributed declaration conflict in prefix")
        messages.append({"json_line": number, "file": row["fileName"], "line": line, "column": col,
                         "severity": row["severity"], "worker_origin": original})
    errors_found = any(m["severity"] == "error" for m in messages)
    if status in (0, 1) and errors_found != (status == 1):
        problems.append("diagnostic exit disagrees with native error messages")
    result = []
    for entry in entries:
        group = at.pop(entry["line"], [])
        reasons = []
        axioms = None
        if len(group) != 1:
            reasons.append("missing report" if not group else "multiple messages at command")
        else:
            _, col, row = group[0]
            if (col != entry["column"] or row["severity"] != "information" or
                    row.get("endPos") != {"line": entry["line"], "column": 6} or
                    row.get("isSilent") is not False):
                reasons.append("wrong position or message severity")
            else:
                axioms = axiom_list(row["data"], entry["name"])
                if axioms is None:
                    reasons.append("incomplete or differently named axiom report")
                elif set(axioms) - ALLOWED:
                    reasons.append("nonstandard axioms in report")
        if entry["name"] in conflicts:
            reasons.append("conflicting declaration in original aggregate")
        result.append({**entry, "json_lines": [m[0] for m in group], "axioms": axioms, "issues": reasons})
    end = result.pop()
    if (end["issues"] or end["axioms"] != [] or not messages or
        end["json_lines"] != [messages[-1]["json_line"]]):
        problems.append("missing, misplaced or incorrect final control")
    if at:
        problems.append("unexpected message after final command")
    for item in result:
        item["observation"] = ("standard_axioms_reported" if not item["issues"] and not problems
                               else "unverified")
    return {"stream_issues": problems, "exit_code": status, "end_control": end,
            "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr),
            "observations": result, "message_locations": messages,
            "counts": dict(Counter(r["observation"] for r in result))}


def run(worker_dir, worker_commit, upstream_dir, upstream_commit, out):
    assembled = load_assembler()
    worker = assembled.Snapshot(worker_dir, worker_commit)
    upstream = assembled.Snapshot(upstream_dir, upstream_commit)
    prefix, reproduced = assembled.assemble(worker, upstream)
    received = json.loads((out / "assembly.json").read_bytes())
    reproduced_json = json.loads(json.dumps(reproduced))
    check(all(k in received and received[k] == v for k, v in reproduced_json.items()),
          "assembly receipt mismatch")
    check((upstream.repo / assembled.PROOF).read_bytes() == prefix, "stock proof bytes differ")
    verdict_raw = (out / "verdict.json").read_bytes()
    stock_raw = (out / "receipt.json").read_bytes()
    verdict, stock = json.loads(verdict_raw), json.loads(stock_raw)
    check(verdict.get("verdict") == "rejected" and type(stock.get("exit_code")) is int and stock["exit_code"] == 1 and
          stock["verdict"] == verdict and
          stock["event_commit"] == worker_commit and stock["upstream_base"] == upstream_commit and
          stock["proof_path"] == assembled.PROOF and stock["proof_sha256"] == sha(prefix) and
          stock["proof_git_blob"] == assembled.oid(prefix), "expected matching rejected stock receipt")
    manifest_path = f"{assembled.BASE}/modules.json"
    manifest = json.loads(worker.read(manifest_path))
    image, entries = make_footer(prefix, received["modules"], manifest)
    mapping = source_map(assembled, worker, received, prefix)
    file = (out / "W863RejectedDiagnostics.lean").resolve()
    file.write_bytes(image)
    check(file.read_bytes() == image, "generated source write failed")
    command = ["timeout", "--kill-after=10", "1800", "lake", "env", "lean",
               "-DautoImplicit=false", "--json", str(file)]
    binding = {"purpose": "individual kernel axiom observations on an aggregate rejected by stock",
               "interpretation": "Each observed name existed at the end of this diagnostic process. "
                                 "Prefix errors and warnings remain in the unmodified native streams.",
               "worker": worker_commit, "upstream": upstream_commit,
               "stock_verdict_sha256": sha(verdict_raw), "stock_receipt_sha256": sha(stock_raw),
               "prefix_bytes": len(prefix), "prefix_git_blob": assembled.oid(prefix),
               "prefix_sha256": sha(prefix), "generated_bytes": len(image),
               "generated_sha256": sha(image), "generated_file": str(file),
               "manifest": worker.inputs[manifest_path], "command": command,
               "module_blobs": {m: received["worker_inputs"][f"{assembled.BASE}/{m}.lean"]["blob"]
                                for m in received["modules"]}}
    write_json(out / "diagnostic-plan.json", {**binding, "commands": entries})
    stdout, stderr = out / "diagnostics.jsonl", out / "diagnostics.stderr"
    with stdout.open("wb") as output, stderr.open("wb") as errors:
        process = subprocess.run(command, stdout=output, stderr=errors,
                                 env={**os.environ, "LEAN_NUM_THREADS": "2"}, check=False)
    (out / "diagnostics-exit.txt").write_text(f"{process.returncode}\n", encoding="ascii")
    raw = stdout.read_bytes()
    report = observe(file, image, entries, mapping, raw, stderr.read_bytes(), process.returncode)
    write_json(out / "diagnostic-axioms.json", {**binding, **report})
    print("DIAGNOSTICS_SHA256", sha(raw))
    for number, line in enumerate(raw.splitlines(), 1):
        try:
            row = json.loads(line)
            if isinstance(row, dict) and row.get("severity") == "error":
                print("W863_DIAGNOSTIC", json.dumps(row, ensure_ascii=True, separators=(",", ":")))
        except (UnicodeDecodeError, ValueError):
            print("W863_INVALID_DIAGNOSTIC_JSON_LINE", number)
    print("W863_REJECTED_AGGREGATE_OBSERVATIONS",
          json.dumps({"counts": report["counts"], "stream_issues": report["stream_issues"],
                      "diagnostic_exit": process.returncode, "generated_sha256": sha(image),
                      "report_sha256": sha((out / "diagnostic-axioms.json").read_bytes())}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker_dir", type=Path)
    parser.add_argument("worker_commit")
    parser.add_argument("upstream_dir", type=Path)
    parser.add_argument("upstream_commit")
    parser.add_argument("out", type=Path)
    run(**vars(parser.parse_args()))
