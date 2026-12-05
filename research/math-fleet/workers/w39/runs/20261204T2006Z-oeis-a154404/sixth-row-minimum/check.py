"""Compile the archived prerequisites once and join the lower bound with a sharp witness."""
import argparse
import hashlib
import importlib.util
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = HERE.parent
OLD = RUN / "review/kernel-47449013231/artifact"
SHARP = RUN / "review/kernel-47453029517"
ENTRY = "W39SixthRowMinimum"
THEOREM = "W39SixthRow.arbitrarily_large_at_minimum"
GENERIC = ["OMAStatements/S_oeis_a154404", "ResidualCertificate", "BoundedCount",
           "WitnessLower", "FiniteRowCover", "LiftedRowCover", "PartialRowCover"]


def pinned(path, sha):
    data = path.read_bytes()
    obj = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if obj != sha:
        raise ValueError(f"wrong git blob at {path}: {obj}")
    return data


def restore(out):
    old = json.loads(pinned(OLD / "result.json", "3437fe728d8fe869b03c14f1f445204b19ef4c72"))
    manifest = json.loads(pinned(OLD / "manifest.json", "4944d156bf3f45d5ced3b38eb29e2afb73d2c016"))
    sharp = json.loads(pinned(SHARP / "result-from-runner-stdout.json",
                              "8181cb986b401a44208eee061023cae09cc244c1"))
    if old["status"] != "kernel_checked" or sharp["status"] != "kernel_checked":
        raise ValueError("unaccepted input trace")
    old_trace = GENERIC + [m for group in manifest["phases"].values() for m in group]
    sharp_trace = GENERIC[:4] + ["W39SixthRowNumbers", "W39SixthRow", "W39SixthRowAudit"]
    if (old_trace[-2:] != ["W39FiveRowsFinal", manifest["audit"]] or
        [c["module"] for c in old["commands"]] != old_trace or
        [c["module"] for c in sharp["commands"]] != sharp_trace):
        raise ValueError("invalid archived dependency order")
    restored = {}
    for base, commands in [(OLD, old["commands"][:-1]), (SHARP / "artifact", sharp["commands"][:-1])]:
        for cmd in commands:
            name = cmd["module"]
            source = (base / (name + ".lean")).read_bytes()
            sha = hashlib.sha256(source).hexdigest()
            if cmd["exit"] != 0 or sha != cmd["source_sha256"]:
                raise ValueError(f"source mismatch for {name}")
            if name in restored:
                if restored[name] != sha:
                    raise ValueError("common prerequisite differs: " + name)
                continue
            dest = out / (name + ".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(source)
            restored[name] = sha
    if len(restored) != 38:
        raise ValueError("wrong number of distinct prerequisite modules")
    source = pinned(HERE / (ENTRY + ".lean"), "95fec319fbce25abffcbd80c4c8d881c4f69fb44")
    (out / (ENTRY + ".lean")).write_bytes(source)
    return [*restored, ENTRY]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    out = args.results.resolve()
    out.mkdir(parents=True, exist_ok=True)
    original = RUN / "two-row/check.py"
    pinned(original, "6d9c818c5983591ffeb7790962875228b86971d1")
    spec = importlib.util.spec_from_file_location("original_lean_runner", original)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    modules = restore(out)
    compiler, version, env = runner.checked_environment(args.formal.resolve(), out)
    for module in modules:
        runner.run_module(module, compiler, env, out, False)
    log = (out / (ENTRY + ".log")).read_text()
    print(log, end="", flush=True)
    pattern = r"^'" + re.escape(THEOREM) + r"' depends on axioms: \[([^\]]*)\]$"
    lines = re.findall(pattern, log, re.M)
    if len(lines) != 1:
        raise ValueError("missing or duplicated final axiom report")
    axioms = sorted(x.strip() for x in lines[0].split(",") if x.strip())
    if not set(axioms) <= runner.ALLOWED:
        raise ValueError(f"unexpected axioms: {axioms}")
    commands = [json.loads(line) for line in (out / "commands.jsonl").read_text().splitlines()]
    if [c["module"] for c in commands] != modules or any(c["exit"] != 0 for c in commands):
        raise ValueError("incomplete or repeated compilation")
    if any(not (out / (m + ".olean")).is_file() for m in modules):
        raise ValueError("compiled module missing")
    compiled = {str(p.relative_to(out)): {"bytes": p.stat().st_size, "sha256": runner.sha256(p)}
                for p in sorted(out.rglob("*.olean*")) if p.is_file()}
    result = {
        "status": "kernel_checked", "theorem": THEOREM,
        "scope": "arbitrarily large members of the original odd progression have least registered Catalan index six",
        "fibonacci_index": 27, "catalan_index": 6, "root_established": False, "official_checked": False,
        "formal_commit": runner.FORMAL, "mathlib_commit": runner.MATHLIB, "toolchain": version,
        "lower_bound_input_run": 47449013231, "attainment_input_run": 47453029517,
        "statement_git_blob": runner.STATEMENT, "command_count": len(commands), "axioms": {THEOREM: axioms},
        "commands": commands, "compiled": compiled,
    }
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
