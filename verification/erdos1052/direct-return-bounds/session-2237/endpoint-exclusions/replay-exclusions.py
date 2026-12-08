"""Rebuild eighteen Lean modules from source, audit the exported theorems, and fresh-replay each module."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FLAGS = ["-j1", "-DElab.async=false", "-DwarningAsError=true"]
PARENT = ("EndpointSieve", "PowerResidues", "FiniteCapacity", "DyadicOrder", "EndpointDyadicPrimes")
ODD = ("ReturnPower", "ReturnTimes", "OrderDivisors", "SeedReturns")
EXCLUSIONS = (
    "IntermediatePrimes", "SuccessorExclusions", "FactoredUnitary", "SecondPrimes",
    "SurvivingBounds", "NextSeedWitnesses", "NextSeedBounds", "NextSeedPrimes",
)
MODULES = ("DirectReturnBounds", *PARENT, *ODD, *EXCLUSIONS)
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
EXPORTS = {
    "DirectReturnBounds": "level18 level24 endpoint18 endpoint24",
    "DirectReturnEndpointSieve": "free_join free_sound prime_by_sieve",
    "DirectReturnPower": "squarePow_eq to_divisor transfer strictly_separated",
    "FiniteCapacity": "capacity",
    "DyadicOrder": "no_early_return",
    "DirectReturnEndpoints": "prime_of_dyadic prime18 prime24 least18 least24",
    "ReturnPower": "loop_eq powMod_eq",
    "ReturnTimes": "power_at_remainder gcd_return primitive_of_proper_divisors residue_iff negative_iff negative_times",
    "ReturnOrderDivisors": "proper18 proper24 full18 full24 half18 half24",
    "DirectReturnSeeds": "times18 times24 least18 least24 first18 first24",
    "EndpointIntermediate": "p5 p11 p17 p109 p614766409",
    "EndpointSuccessors": (
        "pairFiveEleven_of_paired endpoint18_absent endpoint24_absent residue18_forbidden "
        "residue24_forbidden multiplier18_forbidden multiplier24_forbidden"
    ),
    "EndpointFactored": (
        "PrimePowerFactorization.support no_nine ordinary_successors paired_successors seed_component "
        "endpoint18_absent endpoint24_absent residue18_forbidden residue24_forbidden "
        "multiplier18_forbidden multiplier24_forbidden"
    ),
    "DirectReturnSecond": (
        "prime18 prime24 congruences18 congruences24 negative_seed no_odd_negative_of_even_negative "
        "no_negative_of_odd_return no_odd_seed18 no_seed24"
    ),
    "EndpointSurvivingBounds": "stride after18 after24 level18 level24",
    "NextSeedWitnesses": "prime18 witness18 prime24 witness24",
    "NextSeedBounds": "lower18 lower24",
    "NextSeedPrimes": "least18 least24 unitary18 unitary24",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(receipt, report):
    with tempfile.NamedTemporaryFile(mode="w", dir=receipt.parent, delete=False) as draft:
        json.dump(report, draft, indent=2)
        draft.write("\n")
    os.replace(draft.name, receipt)


def parse_axioms(output, names):
    pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
    audits = {}
    for line in output.splitlines():
        if not line.strip():
            continue
        match = pattern.fullmatch(line)
        if not match:
            raise ValueError(f"Unexpected axiom audit output: {line}")
        name, dependencies = match.groups()
        if name in audits:
            raise ValueError(f"Duplicate audit for {name}")
        audits[name] = dependencies.split(", ") if dependencies else []
        if not set(audits[name]) <= ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axiom for {name}: {audits[name]}")
    if set(audits) != set(names):
        raise ValueError(f"Axiom audit name mismatch: {set(audits).symmetric_difference(names)}")
    return audits


def replay(args, work, report):
    # A persistent directory may be resumed only from the original clean build.
    # In particular, do not let unrelated project or Init objects shadow imports.
    allowed = {"Audit.lean"} | {
        module + suffix for module in MODULES for suffix in
        (".lean", ".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
    }
    unexpected = {p.name for p in work.iterdir()} - allowed
    if unexpected:
        raise ValueError(f"Unexpected files in replay directory: {sorted(unexpected)}")
    if not args.resume and any(work.iterdir()):
        raise ValueError("Use an empty workspace for a new run.")
    root = Path(__file__).resolve().parent
    odd = args.odd or root.parent / "odd-multiplier"
    for module in MODULES:
        filename = module + ".lean"
        if module == "DirectReturnBounds":
            source = args.bounds
        elif module in PARENT:
            source = root.parent / filename
        elif module in ODD:
            source = odd / filename
        else:
            source = root / filename
        shutil.copyfile(source, work / filename)
        report["sources"][filename] = digest(work / filename)
    env = dict(os.environ)
    env.pop("LEAN_SYSROOT", None)
    env["LEAN_NUM_THREADS"] = "1"
    env["MALLOC_ARENA_MAX"] = "1"
    report["checker_environment"] = {"LEAN_NUM_THREADS": "1", "MALLOC_ARENA_MAX": "1"}
    if hasattr(os, "sched_getaffinity") and hasattr(os, "sched_setaffinity"):
        core = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {core})
        report["checker_environment"]["cpu_affinity"] = [core]
    env["LEAN_PATH"] = str(work)
    env["PATH"] = str(args.bin.resolve()) + os.pathsep + env["PATH"]

    def run(argv):
        # Retry a killed process once, keeping its complete transcript in the receipt.
        for attempt in range(2):
            started = time.monotonic()
            result = subprocess.run(argv, env=env, cwd=work, capture_output=True, text=True)
            report["commands"].append({
                "argv": argv, "exit": result.returncode, "stdout": result.stdout, "stderr": result.stderr,
                "seconds": round(time.monotonic() - started, 3),
            })
            save(args.receipt, report)
            if result.returncode == 0:
                return result.stdout + result.stderr
            if result.returncode != -9 or attempt == 1:
                raise RuntimeError(f"{argv} exited {result.returncode}\n{result.stdout}{result.stderr}")
            print(f"Signal 9; retrying {argv}", flush=True)

    version = run(["lean", "--version"]).strip()
    if not re.search(r"\bversion 4\.33\.1\b", version) or KERNEL not in version:
        raise RuntimeError(f"Unexpected toolchain: {version}")
    report["toolchain"] = version
    for name in ("lean", "leanchecker"):
        report["binary_sha256"][name] = digest(args.bin / name)

    if args.resume:
        prior = json.loads(args.resume.read_text())
        for key in ("pinned_lean_commit", "module_order", "toolchain", "binary_sha256", "sources"):
            if prior[key] != report[key]:
                raise ValueError(f"Prior build disagrees on {key}")
        for module in MODULES:
            compile_command = ["lean", *FLAGS, "-o", module + ".olean", module + ".lean"]
            if not any(c["argv"] == compile_command and c["exit"] == 0 for c in prior["commands"]):
                raise ValueError(f"Missing successful clean compile for {module}")
        expected = {m+s for m in MODULES for s in (".olean", ".olean.private", ".olean.server")}
        if set(prior["objects"]) != expected:
            raise ValueError("Missing or unexpected prior Lean object")
        for filename, expected_sum in prior["objects"].items():
            if digest(work / filename) != expected_sum:
                raise ValueError(f"Object differs from the original build: {filename}")
        report["objects"].update(prior["objects"])
        report["prior_attempt"] = {
            "sha256": digest(args.resume), "driver_sha256": prior["driver_sha256"],
            "result": prior["result"], "error": prior.get("error"),
            "command_count": len(prior["commands"]),
        }
        report["commands"] = prior["commands"] + report["commands"]
        for module in prior.get("fresh_replays", []):
            argv = ["leanchecker", "--fresh", "-v", module]
            if not any(c["argv"] == argv and c["exit"] == 0 and
                       f"replaying {module} with --fresh" in c["stdout"] + c["stderr"]
                       for c in prior["commands"]):
                raise ValueError(f"Missing successful prior fresh replay for {module}")
            report["fresh_replays"].append(module)
        save(args.receipt, report)
    else:
        for module in MODULES:
            print("Compiling", module, flush=True)
            run(["lean", *FLAGS, "-o", module + ".olean", module + ".lean"])
            for artifact in sorted(work.glob(module + ".olean*")):
                report["objects"][artifact.name] = digest(artifact)
            if module + ".olean" not in report["objects"]:
                raise RuntimeError(f"Missing compiled object for {module}")

    names = [f"{ns}.{theorem}" for ns, members in EXPORTS.items() for theorem in members.split()]
    audit_text = "module\nprelude\n" + "".join(f"import {m}\n" for m in MODULES)
    audit_text += "\n" + "".join(f"#print axioms {name}\n" for name in names)
    audit = work / "Audit.lean"
    audit.write_text(audit_text)
    report["audit"] = {"source": audit_text, "sha256": digest(audit)}
    report["axioms"] = parse_axioms(run(["lean", *FLAGS, audit.name]), names)

    for module in MODULES:
        if module in report["fresh_replays"]:
            continue
        print("Replaying", module, flush=True)
        output = run(["leanchecker", "--fresh", "-v", module])
        if f"replaying {module} with --fresh" not in output:
            raise RuntimeError(f"Missing fresh replay marker for {module}: {output}")
        report["fresh_replays"].append(module)
        save(args.receipt, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True, help="bin directory of pinned Lean distribution")
    parser.add_argument("--bounds", type=Path, required=True, help="path to the upstream DirectReturnBounds.lean")
    parser.add_argument("--odd", type=Path, help="odd-multiplier module directory (default: ../odd-multiplier)")
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--work", type=Path, help="persistent isolated directory (empty for a new run)")
    parser.add_argument("--resume", type=Path, help="prior receipt for an exact-hash-verified workspace")
    args = parser.parse_args()
    if args.resume and not args.work:
        parser.error("--resume requires --work")
    args.receipt = args.receipt.resolve()
    report = {
        "session": "sess-20261208-2237-8516", "result": "in progress",
        "scope": "Finite endpoint exclusions, least seed primes above the first endpoints, and conditional unitary bounds at levels 18 and 24.",
        "pinned_lean_commit": KERNEL, "module_order": list(MODULES),
        "driver_sha256": digest(Path(__file__)), "binary_sha256": {}, "sources": {}, "objects": {},
        "commands": [], "axioms": {}, "fresh_replays": [],
    }
    try:
        if args.work:
            args.work.mkdir(parents=True, exist_ok=True)
            replay(args, args.work.resolve(), report)
        else:
            with tempfile.TemporaryDirectory(prefix="endpoint-exclusions-") as tmp:
                replay(args, Path(tmp), report)
    except Exception as error:
        report["result"] = "failed"
        report["error"] = str(error)
        save(args.receipt, report)
        raise
    report["result"] = "accepted"
    save(args.receipt, report)
    print(f"Accepted {len(MODULES)} modules and {len(report['axioms'])} theorem audits.", flush=True)


if __name__ == "__main__":
    main()
