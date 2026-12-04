"""Compile the frozen statement and helper, then inspect actual Lean axiom reports."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from build_run import build
from build_pratt import build as build_exact
from build_fermat import build as build_fermat
from build_three import CASES, build_case


FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LOCK = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STATEMENT_BLOB = "0272067ceb5dbe22f40398c65439db9d639994f3"
NAMES = (
    "rejected_iff", "a_pos_iff_residual", "pow_le_fib", "twice_catalan_le_next",
    "catalan_monotone", "pow_le_catalan", "fib_index_le", "catalan_index_le",
    "a_zero_iff_certificate", "counterexample_of_certificate",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def output(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(formal, results, commands, group="all", phase="all", split_exact=False):
    packet = Path(__file__).resolve().parent
    require(output(["git", "rev-parse", "HEAD"], formal) == FORMAL, "formal-conjectures pin")
    require(hashlib.sha256((formal / "lake-manifest.json").read_bytes()).hexdigest() == LOCK,
            "dependency lock")
    require(output(["git", "rev-parse", "HEAD"], formal / ".lake/packages/mathlib") == MATHLIB,
            "Mathlib pin")
    compiler = output(["elan", "which", "lean"], formal)
    version = output([compiler, "--version"], formal)
    require("4.33.1" in version and COMPILER[:12] in version, "compiler pin")
    paths = output(["lake", "env", "printenv", "LEAN_PATH"], formal).split(os.pathsep)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(results)] + [str((formal / p).resolve()) for p in paths if p])

    source = (packet / "registered-statement.lean").read_bytes()
    require(hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest() == STATEMENT_BLOB,
            "registered source blob")
    module = results / "OMAStatements" / "S_oeis_a154404.lean"
    module.parent.mkdir(exist_ok=True)
    module.write_bytes(source)
    helper = results / "ResidualCertificate.lean"
    shutil.copyfile(packet / helper.name, helper)
    require(hashlib.sha256(helper.read_bytes()).hexdigest() ==
            "3d834478c2c1df2637681bcdf3a3d1757b1982b81a2d1366509bfff5d4407fbb",
            "first checked helper changed")
    certificate = packet / "certificate-84946903395355.json"
    require(hashlib.sha256(certificate.read_bytes()).hexdigest() == "6ee7f2db62f91478dc6e70d21c228fca4cf2df73e94bdfe9afd53f63e72a07b9", "certificate hash")
    require(build(certificate) == (packet / "FourUpper.lean").read_text(), "generated proof differs")
    witnesses = packet / "witness-84946903395355.json"
    require(hashlib.sha256(witnesses.read_bytes()).hexdigest() == "08e1253932c71893339ee0fd803aafb3dc5c819866d6ada3e5705f83b651a923", "witness hash")
    require(build_exact(json.loads(witnesses.read_text())) == (packet / "FourExact.lean").read_text(),
            "generated Lucas proof differs")
    sample = 1427247692705959880439315947500961989719490561
    require(build_fermat(sample, 2) == (packet / "FermatRegression.lean").read_text(),
            "generated Fermat witness differs")
    common_names = ["HouZengCertificate." + n for n in (*NAMES, "a_le_exception_card",
                    "centralValue_eq", "catalanValue_eq", "row_covers")]
    common_names += ["HouZengPratt.pow_step", "HouZengPratt.chain_sound"]
    witness_name = "HouZengCertificate.count_ge_witnesses"
    count = "OMA.S_oeis_a154404.a"
    first_n = 84946903395355
    cases = {
        "four": {
            "sources": ("FourUpper.lean", "FourExact.lean"),
            "names": ["HouZengRegression.count_le", "HouZengFour.count_ge", "HouZengFour.count_eq"]
                      + ["HouZengFour.prime" + str(w["p"]) for w in json.loads(witnesses.read_text())["representations"]],
            "checks": [f"example : {count} {first_n} = 4 := HouZengFour.count_eq",
                       f"example : {count} {first_n} ≤ 4 := HouZengRegression.count_le"],
            "counts": {str(first_n): 4},
        },
        "fermat": {
            "sources": ("FermatCertificate.lean", "FermatRegression.lean"),
            "names": ["HouZengCertificate." + n for n in ("rejected_of_fermat", "rejected_of_fermat_chain",
                      "evidence_iff_rejected", "a_zero_iff_mixed_certificate", "counterexample_of_mixed_certificate")]
                     + ["HouZengFermatRegression.example_evidence", "HouZengFermatRegression.example_rejected"],
            "checks": [f"example : HouZengCertificate.Rejected {sample} := HouZengFermatRegression.example_rejected"],
            "counts": {},
        },
    }
    for n, prefix, cert_hash, witness_hash in CASES:
        cert = packet / f"certificate-{n}.json"
        wit = packet / f"witnesses-{n}.json"
        require(hashlib.sha256(cert.read_bytes()).hexdigest() == cert_hash, f"search certificate {n}")
        require(hashlib.sha256(wit.read_bytes()).hexdigest() == witness_hash, f"witnesses {n}")
        generated_sources = build_case(cert, wit, n, prefix)
        for filename, generated in generated_sources.items():
            require(generated == (packet / filename).read_text(), f"generated proof differs in {filename}")
        upper = f"HouZengUpperN{n}"
        exact = f"HouZengExactN{n}"
        reps = json.loads(wit.read_text())["representations"]
        checks = [f"example : {count} {n} ≤ 3 := {upper}.count_le",
                  f"example : 3 ≤ {count} {n} := {exact}.count_ge",
                  f"example : {count} {n} = 3 := {exact}.count_eq"]
        if split_exact:
            for row in reps:
                p, s, t = row["p"], row["s"], row["t"]
                checks.append(f"example : HouZengCertificate.WitnessAt {n} ({p}, {s}, {t}) := {exact}.witness{p}")
        cases[prefix.lower()] = {
            "sources": (prefix + "Upper.lean", prefix + "Exact.lean"),
            "names": [upper + ".count_le", exact + ".count_ge", exact + ".count_eq"] +
                     [exact + ".prime" + str(w["p"]) for w in reps],
            "checks": checks,
            "counts": {str(n): 3},
        }
    selected = list(cases) if group == "all" else [group]
    names = list(common_names)
    support = ["BoundedCount.lean", "PrattSteps.lean"]
    if any(key != "fermat" for key in selected):
        names.append(witness_name)
        support.append("WitnessLower.lean")
        if split_exact:
            support.append("FastWitness.lean")
            names.extend(["HouZengCertificate.witnessAt_of_fast",
                          "HouZengCertificate.count_ge_of_card_witnesses"])
    jobs = [("support", "OMAStatements/S_oeis_a154404.lean"), ("support", helper.name)]
    jobs.extend(("support", f) for f in support)
    audit_lines = []
    checks = []
    checked_counts = {}
    split_sources = {}
    original_exact_sha256 = {}
    for key in selected:
        spec = cases[key]
        upper, exact = spec["sources"]
        jobs.append(("upper", upper))
        if split_exact and key != "fermat":
            canonical = packet / exact
            original_exact_sha256[exact] = hashlib.sha256(canonical.read_bytes()).hexdigest()
            chunks = json.loads(subprocess.check_output(
                ["node", str(packet / "split_finite.mjs"), str(canonical)], text=True))
            for chunk in chunks:
                filename = chunk["name"] + ".lean"
                require(filename not in split_sources, f"duplicate split module {filename}")
                split_sources[filename] = chunk["source"]
                namespace = re.search(r"^namespace (\w+)$", chunk["source"], re.MULTILINE)
                require(namespace, f"missing namespace in {filename}")
                for theorem in re.findall(r"^theorem (\w+) :", chunk["source"], re.MULTILINE):
                    names.append(f"{namespace[1]}.{theorem}")
                jobs.append((chunk["phase"], filename))
        else:
            jobs.append(("exact", exact))
        audit_lines.append("import " + Path(exact).stem)
        checks.extend(spec["checks"])
        names.extend(spec["names"])
        checked_counts.update(spec["counts"])
    modules = [filename for _, filename in jobs[2:]]
    for filename in modules:
        if filename in split_sources:
            (results / filename).write_text(split_sources[filename])
        else:
            shutil.copyfile(packet / filename, results / filename)
    names = list(dict.fromkeys(names))
    if split_sources:
        audit_lines.append("attribute [local irreducible] OMA.S_oeis_a154404.a")
    audit_lines.extend(checks)
    audit_lines += ["#print axioms " + name for name in names]
    audit = results / "Audit.lean"
    audit.write_text("\n".join(audit_lines) + "\n")
    jobs.append(("audit", audit.name))
    for job_phase, filename in jobs:
        if phase != "all" and phase != job_phase:
            continue
        label = Path(filename).stem
        args = [filename] if job_phase == "audit" else ["-o", str(Path(filename).with_suffix(".olean")), filename]
        cmd = [compiler, *args]
        started = time.monotonic()
        timeout = 600
        log_path = results / f"{label}.log"
        stage = {"label": label, "command": cmd, "working_directory": str(results),
                 "timeout_seconds": timeout, "status": "running", "exit_code": None}
        commands.append(stage)
        print(json.dumps(stage), flush=True)
        with (results / "commands.log").open("a") as trace:
            trace.write(json.dumps(stage) + "\n")
        with log_path.open("wb") as logfile:
            try:
                result = subprocess.run(cmd, cwd=results, env=env, stdout=logfile,
                                        stderr=subprocess.STDOUT, timeout=timeout)
                stage.update(status="passed" if result.returncode == 0 else "failed", exit_code=result.returncode)
            except subprocess.TimeoutExpired:
                stage.update(status="timed_out")
            except OSError as error:
                logfile.write(str(error).encode())
                stage.update(status="launch_failed")
        raw = log_path.read_bytes()
        stage.update(elapsed_seconds=round(time.monotonic() - started, 3),
                     log_bytes=len(raw), log_sha256=hashlib.sha256(raw).hexdigest())
        with (results / "commands.log").open("a") as trace:
            trace.write(json.dumps(stage) + "\n")
        print(raw.decode("utf-8", "replace"), flush=True)
        print(json.dumps(stage), flush=True)
        require(stage["status"] == "passed",
                f"{label} {stage['status']} after {stage['elapsed_seconds']}s, exit {stage['exit_code']}")
    if phase not in {"all", "audit"}:
        return {"status": "stage_passed", "root_established": False, "official_checked": False,
                "toolchain": version, "statement_git_blob": STATEMENT_BLOB}
    if phase == "audit":
        preceding = []
        prime_phases = ["prime-batch-1", "prime-batch-2"] if split_sources else []
        for earlier in ("support", "upper", *prime_phases, "exact"):
            previous = json.loads((results / f"result-{earlier}.json").read_bytes())
            require(previous.get("split_exact", False) == split_exact and
                    previous["group"] == group and previous["phase"] == earlier and
                    previous["status"] == "stage_passed", f"missing successful {earlier} stage")
            preceding.extend(previous["commands"])
        commands[:0] = preceding
    log = (results / "Audit.log").read_text()
    reports = {}
    for name in names:
        matches = re.findall(r"'" + re.escape(name) +
                             r"' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", log)
        require(len(matches) == 1, f"ambiguous or missing axiom report for {name}")
        values = re.search(r"\[([^\]]*)\]", matches[0])
        axioms = sorted(x.strip() for x in values[1].split(",") if x.strip()) if values else []
        require(set(axioms) <= ALLOWED, f"unexpected axioms for {name}: {axioms}")
        reports[name] = axioms
    record = {"status": "kernel_checked", "scope": "finite count or Fermat rejection",
            "checked_counts": checked_counts, "checked_statements": checks,
            "module_sha256": {f: hashlib.sha256((results / f).read_bytes()).hexdigest()
                              for f in modules},
            "root_established": False, "submitted": False, "official_checked": False,
            "toolchain": version, "formal_commit": FORMAL, "mathlib_commit": MATHLIB,
            "statement_git_blob": STATEMENT_BLOB,
            "helper_sha256": hashlib.sha256(helper.read_bytes()).hexdigest(), "axioms": reports}
    if original_exact_sha256:
        record["original_exact_sha256"] = original_exact_sha256
    if "fermat" in selected:
        record.update(fermat_residual=str(sample), fermat_base=2)
    if group == "all":
        record.update(scope="four exact finite counts and Fermat rejection",
                      checked_statement=f"{count} {first_n} = 4",
                      additional_checked_counts={str(n): 3 for n, *_ in CASES},
                      certificate_sha256=hashlib.sha256(certificate.read_bytes()).hexdigest())
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    parser.add_argument("--group", choices=("all", "four", "three", "secondthree", "thirdthree", "fermat"), default="all")
    parser.add_argument("--split-exact", action="store_true",
                        help="compile finite Lucas certificates and witness counts in separate modules")
    parser.add_argument("--phase", default="all",
                        choices=("all", "support", "upper", "prime-batch-1", "prime-batch-2", "exact", "audit"))
    args = parser.parse_args()
    if args.phase.startswith("prime-batch-") and (not args.split_exact or args.group == "fermat"):
        parser.error("prime batches require --split-exact and a finite-count group")
    results = args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    commands = []
    try:
        record = check(args.formal.resolve(), results, commands, args.group, args.phase, args.split_exact)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        record = {"status": "failed", "error": str(error), "root_established": False,
                  "official_checked": False}
    record.update(commands=commands, group=args.group, phase=args.phase, split_exact=args.split_exact)
    output_file = "result.json" if args.phase in {"all", "audit"} else f"result-{args.phase}.json"
    (results / output_file).write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record), flush=True)
    return 0 if record["status"] in {"kernel_checked", "stage_passed"} else 1


if __name__ == "__main__":
    sys.exit(main())
