"""Bounded native Windows diagnostic of the exact prospective H3 reduction."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path.cwd()
WORKER = ROOT / "worker"
CANONICAL = ROOT / "canonical"
FORMAL = ROOT / "formal"
RESULTS = ROOT / "results"
SOURCE_PATH = "research/math-fleet/workers/w9061635/verification/h3-reduction-candidate/reductions/oeis-a059958.R1.H2.R1.H3.R1.lean"
TARGET_PATH = "reductions/oeis-a059958.R1.H2.R1.H3.R1.lean"
SOURCE_COMMIT = "8bb2191d16fa2e5ee44132f02b7179978653bcf2"
SOURCE_BLOB = "97b9239fd68f3d906cf885513281c0fa4c6df356"
CANONICAL_COMMIT = "011441f1e7a48845896ec6527c08d583be64330e"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
AUDITS = ["WilsonCRT.prime_cut_family","WilsonCRT.ordered_root_family","WilsonCRT.witness_of_good_step","WilsonCRT.fixed_prime_witness","WilsonCRT.cofactor_bound_of_short_witness","WilsonCRT.forward_of_factor_width","WilsonCRT.cyclic_entry_factorization","WilsonCRT.forward_product_step","WilsonCRT.cyclic_step_fixed_free","WilsonCRT.forward_cyclic_residues","WilsonCRT.close_forward_moduli","WilsonCRT.totient_support_witness","WilsonCRT.totient_cofactor_bound","WilsonCRT.explicit_upper_witness","WilsonCRT.earlier_from_explicit_upper","OMA.R_oeis_a059958_R1_H2_R1_H3_R1.main"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def output(command, directory):
    return subprocess.check_output(command, cwd=directory, text=True, encoding="utf-8").strip()

def write_json(name, value):
    (RESULTS / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

def execute(label, command, limit):
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    begin = time.monotonic()
    print(json.dumps({"starting": label, "command": command, "timeout_seconds": limit}), flush=True)
    process = subprocess.Popen(command, cwd=FORMAL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    timed_out = False
    termination = None
    try:
        stdout, stderr = process.communicate(timeout=limit)
        native_exit = process.returncode
    except subprocess.TimeoutExpired:
        timed_out = True
        termination = subprocess.run(
            ["taskkill", "/PID", str(process.pid), "/T", "/F"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        stdout, stderr = process.communicate()
        native_exit = None
        (RESULTS / (label + "-termination.stdout")).write_bytes(termination.stdout)
        (RESULTS / (label + "-termination.stderr")).write_bytes(termination.stderr)
    (RESULTS / (label + ".stdout")).write_bytes(stdout)
    (RESULTS / (label + ".stderr")).write_bytes(stderr)
    row = {
        "name": label, "command": command, "working_directory": str(FORMAL),
        "started_utc": started, "seconds": round(time.monotonic() - begin, 3),
        "native_exit": native_exit, "harness_timeout": timed_out,
        "termination_exit": process.returncode if timed_out else None,
        "taskkill_exit": termination.returncode if termination is not None else None,
        "stdout_sha256": digest(stdout), "stderr_sha256": digest(stderr),
    }
    write_json(label + "-receipt.json", row)
    print(stdout.decode("utf-8", errors="replace"), end="", flush=True)
    print(stderr.decode("utf-8", errors="replace"), end="", file=sys.stderr, flush=True)
    print(json.dumps(row, ensure_ascii=False), flush=True)
    return row, stdout, stderr

def audit(stdout, name, positions, nonce, marker_line):
    messages = []
    malformed = []
    for raw in stdout.decode("utf-8", errors="replace").splitlines():
        if not raw.strip():
            continue
        try:
            messages.append(json.loads(raw))
        except ValueError:
            malformed.append(raw)
    markers = [
        (index, message) for index, message in enumerate(messages)
        if message.get("data") == nonce
        and message.get("fileName") == name
        and message.get("severity") == "information"
        and message.get("pos", {}).get("line") == marker_line
        and message.get("pos", {}).get("column") == 0
    ]
    reports = []
    valid = not malformed and len(markers) == 1
    pattern = re.compile(
        r"^'([^']+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)\s*$"
    )
    for index, message in enumerate(messages):
        text = message.get("data", "")
        if not isinstance(text, str):
            continue
        match = pattern.fullmatch(text)
        if match is None:
            continue
        theorem = match.group(1)
        axioms = [item.strip() for item in (match.group(2) or "").split(",") if item.strip()]
        item = {
            "theorem": theorem, "axioms": axioms,
            "line": message.get("pos", {}).get("line"), "raw": message,
        }
        reports.append(item)
        valid = valid and (
            theorem in positions
            and message.get("fileName") == name
            and message.get("severity") == "information"
            and not message.get("caption")
            and message.get("pos", {}).get("line") == positions.get(theorem)
            and message.get("pos", {}).get("column") == 0
            and index > markers[0][0]
            and set(axioms) <= ALLOWED_AXIOMS
        )
    valid = valid and len(reports) == len(positions)
    valid = valid and {row["theorem"] for row in reports} == set(positions)
    valid = valid and not any(message.get("severity") == "error" for message in messages)
    return valid, {"reports": reports, "markers": markers, "malformed_stdout": malformed}

def main():
    RESULTS.mkdir(exist_ok=True)
    for directory, expected in (
        (WORKER, os.environ["HARNESS_PIN"]),
        (CANONICAL, CANONICAL_COMMIT),
        (FORMAL, FORMAL_COMMIT),
        (FORMAL / ".lake/packages/mathlib", MATHLIB_COMMIT),
    ):
        actual = output(["git", "rev-parse", "HEAD"], directory)
        if actual != expected:
            raise ValueError("immutable checkout mismatch at " + str(directory))
    identities = json.loads((RESULTS / "native-identities.json").read_text(encoding="utf-8"))
    lean = identities["lean"]["path"]
    lake = identities["lake"]["path"]
    version = output([lean, "--version"], FORMAL)
    if LEAN_COMMIT not in version:
        raise ValueError("incorrect native compiler")
    source = (WORKER / SOURCE_PATH).read_bytes()
    if blob(source) != SOURCE_BLOB:
        raise ValueError("candidate byte identity mismatch")
    destination = CANONICAL / TARGET_PATH
    if destination.exists():
        raise ValueError("candidate target already present at the pinned upstream base")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(source)
    (RESULTS / "candidate-original.lean").write_bytes(source)
    lint_command = [
        sys.executable, "-X", "utf8", "-I", str(CANONICAL / "tools/lint.py"),
        TARGET_PATH, str(CANONICAL / "data/catalog.json"),
    ]
    lint = subprocess.run(lint_command, cwd=CANONICAL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    (RESULTS / "stock-lint.stdout").write_bytes(lint.stdout)
    (RESULTS / "stock-lint.stderr").write_bytes(lint.stderr)
    write_json("stock-lint-receipt.json", {
        "command": lint_command, "exit": lint.returncode,
        "lint_sha256": digest((CANONICAL / "tools/lint.py").read_bytes()),
        "canonical_commit": CANONICAL_COMMIT,
    })
    if lint.returncode:
        print(lint.stdout.decode("utf-8", errors="replace"), flush=True)
        print(lint.stderr.decode("utf-8", errors="replace"), flush=True)
        raise SystemExit(lint.returncode)
    lint_result = json.loads(lint.stdout)
    if lint_result.get("theorem") != AUDITS[-1] or lint_result.get("type") != "reduction":
        raise ValueError("stock lint identified an unexpected candidate")
    prerequisites = [
        ("statements/oeis-a059958.lean", "OMAStatements/S_oeis_a059958.lean"),
        ("reductions/oeis-a059958.R1.lean", "OMAReductions/R_oeis_a059958_R1.lean"),
        ("reductions/oeis-a059958.R1.H2.R1.lean", "OMAReductions/R_oeis_a059958_R1_H2_R1.lean"),
    ]
    prerequisite_rows = []
    for upstream_path, module_path in prerequisites:
        data = (CANONICAL / upstream_path).read_bytes()
        relative = Path(module_path)
        target = FORMAL / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        object_file = Path(".lake/build/lib/lean") / relative.with_suffix(".olean")
        (FORMAL / object_file).parent.mkdir(parents=True, exist_ok=True)
        command = [
            lake, "env", lean, "-j2", "-M6800",
            "-o", object_file.as_posix(), relative.as_posix(),
        ]
        row, stdout, stderr = execute(relative.stem, command, 900)
        row.update(source_commit=CANONICAL_COMMIT, source_path=upstream_path,
                   git_blob=blob(data), source_sha256=digest(data))
        prerequisite_rows.append(row)
        write_json("canonical-prerequisites.json", prerequisite_rows)
        if row["native_exit"] != 0 or row["harness_timeout"]:
            raise SystemExit(1)
    name = "WilsonH3Candidate.lean"
    guarded = source.decode("utf-8").rstrip("\n") + "\n"
    guarded += (
        "\nexample : _root_.OMA.R_oeis_a059958_R1_H2_R1_H3_R1.H1 \u2192 "
        "_root_.OMA.R_oeis_a059958_R1_H2_R1_H3_R1.H2 \u2192 "
        "_root_.OMA.R_oeis_a059958_R1_H2_R1.H3 := "
        "_root_.OMA.R_oeis_a059958_R1_H2_R1_H3_R1.main\n"
    )
    nonce = "W9061635_NATIVE_AUDIT_" + os.urandom(16).hex()
    marker_line = guarded.count("\n") + 1
    guarded += '#print "' + nonce + '"\n'
    positions = {}
    for theorem in AUDITS:
        positions[theorem] = guarded.count("\n") + 1
        guarded += "#print axioms _root_." + theorem + "\n"
    (FORMAL / name).write_text(guarded, encoding="utf-8", newline="\n")
    (RESULTS / "candidate-guarded.lean").write_text(guarded, encoding="utf-8", newline="\n")
    command = [
        lake, "env", lean, "--json", "-j2", "-M6800",
        "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", name,
    ]
    row, stdout, stderr = execute("candidate", command, 1800)
    audit_valid, audit_result = audit(stdout, name, positions, nonce, marker_line)
    write_json("axiom-audit.json", audit_result)
    accepted = row["native_exit"] == 0 and not row["harness_timeout"] and audit_valid
    receipt = {
        "status": "NATIVE_KERNEL_PASSED_STOCK_PENDING" if accepted else "NATIVE_DIAGNOSTIC_FAILED",
        "accepted_native": accepted, "stock_verdict": None,
        "source_commit": SOURCE_COMMIT, "source_blob": SOURCE_BLOB,
        "source_sha256": digest(source), "source_path": SOURCE_PATH,
        "upstream_target": TARGET_PATH, "canonical_commit": CANONICAL_COMMIT,
        "formal_commit": FORMAL_COMMIT, "mathlib_commit": MATHLIB_COMMIT,
        "harness_commit": os.environ["HARNESS_PIN"], "workflow_commit": os.environ["GITHUB_SHA"],
        "run_id": os.environ["GITHUB_RUN_ID"], "lean_version": version,
        "compiler": identities, "candidate": row,
        "axiom_reports": len(audit_result["reports"]), "expected_axiom_reports": len(AUDITS),
        "exact_statement_guard": "H1 -> H2 -> _root_.OMA.R_oeis_a059958_R1_H2_R1.H3",
        "filing_status": "PROSPECTIVE_UNCLAIMED",
    }
    write_json("receipt.json", receipt)
    print(json.dumps(receipt, ensure_ascii=False), flush=True)
    if not accepted:
        raise SystemExit(1)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        RESULTS.mkdir(exist_ok=True)
        write_json("harness-error.json", {"error": repr(error), "native_verdict": None})
        raise
