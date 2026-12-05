"""Run the two independent local Fibonacci modules and audit every public theorem."""
import argparse
import hashlib
import importlib.util
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = HERE.parent
STAGES = {
    "W39Cassini": ("W39Cassini", ["iterate_start","step_injective","period_pos","state_injective","fib_reduce","cassini","discriminant","pow_sign","one_square","forbidden","forbidden_translates","quadratic_card","full_period_fiber","fiber_window","prime_fiber_window","common_root_forces_obstruction","same_constant","integer_obstruction_ne_zero","distinct_roots_of_good_characteristic","derivative_nonzero_at_root"]),
    "FibonacciSplit": ("W39.FibonacciSplit", ["scaled_binet", "fib_mod_of_root_period",
                                               "translated_image_of_power_roots"]),
}
RUNNER = "6d9c818c5983591ffeb7790962875228b86971d1"


def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def stage(module, prefix, names, out, runner, compiler, env):
    source = (HERE / (module + ".lean")).read_bytes()
    if re.search(rb"\b(?:axiom|sorry|admit|native_decide|of_decide_eq_true_trustReduction)\b", source):
        raise ValueError("unexpected source token in " + module)
    declared = re.findall(rb"^theorem ([A-Za-z0-9_]+)", source, re.M)
    if [x.decode() for x in declared] != names:
        raise ValueError("unexpected theorem manifest in " + module)
    (out / (module + ".lean")).write_bytes(source)
    keys = [prefix + "." + n for n in names]
    audit = module + "Audit"
    (out / (audit + ".lean")).write_text("import " + module + "\n\n" +
                                         "".join("#print axioms " + k + "\n" for k in keys))
    runner.run_module(module, compiler, env, out, False)
    runner.run_module(audit, compiler, env, out, True)
    log = (out / (audit + ".log")).read_text()
    print(log, end="", flush=True)
    reports = {}
    for k in keys:
        pattern = r"^'" + re.escape(k) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
        hit = re.findall(pattern, log, re.M)
        if len(hit) != 1:
            raise ValueError("missing or duplicated raw kernel report for " + k)
        values = sorted(a.strip() for a in hit[0].split(",") if a.strip())
        if not set(values) <= runner.ALLOWED:
            raise ValueError(f"additional axioms for {k}: {values}")
        reports[k] = values
    print("LOCAL_STAGE=" + json.dumps({"module": module, "blob": git_blob(source),
                                       "axioms": reports}), flush=True)
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--module", choices=[*STAGES, "both"], default="both")
    args = parser.parse_args()
    out = args.results.resolve()
    out.mkdir(parents=True, exist_ok=True)
    helper = RUN / "two-row/check.py"
    if git_blob(helper.read_bytes()) != RUNNER:
        raise ValueError("wrong runner")
    spec = importlib.util.spec_from_file_location("ordinary_kernel", helper)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    compiler, version, env = runner.checked_environment(args.formal.resolve(), out)
    selected = list(STAGES) if args.module == "both" else [args.module]
    reports = {}
    errors = []
    for module in selected:
        prefix, names = STAGES[module]
        try:
            reports.update(stage(module, prefix, names, out, runner, compiler, env))
        except Exception as err:
            print(f"FAIL {module}: {err}", flush=True)
            errors.append(module)
    if errors:
        raise RuntimeError("failed local modules: " + ", ".join(errors))
    commands = [json.loads(line) for line in (out / "commands.jsonl").read_text().splitlines()]
    expected = [name for module in selected for name in [module, module + "Audit"]]
    if [c["module"] for c in commands] != expected or any(c["exit"] != 0 for c in commands):
        raise ValueError("incomplete command trace")
    result = {"status": "kernel_checked", "modules": selected, "toolchain": version,
              "formal_commit": runner.FORMAL, "mathlib_commit": runner.MATHLIB,
              "scope": "finite local Fibonacci support and fiber estimates",
              "root_established": False, "official_checked": False,
              "commands": commands, "axioms": reports}
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
