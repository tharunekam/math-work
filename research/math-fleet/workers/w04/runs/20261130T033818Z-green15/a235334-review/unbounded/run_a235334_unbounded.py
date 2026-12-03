"""Compile the A235334 polynomial-family implication and unbounded-ratio theorem with a fresh import guard."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

SOURCE_SHA = "fe7f8d3416755bbe40aaec1294dba23d917351b85e695b5014178241814cb3c4"
GUARD_SHA = "8460f11dc6ffd34f39a639407c272eb400c3253e0e4a132d9ccf17f6436c131c"
AUDITOR_SHA = "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4"
STEM = "A235334Unbounded"
RATIO_DECL = "A235334Review.cofactorRatiosUnbounded"
FAMILY_DECL = "A235334Review.largerPrimeOfUnboundedFamily"


def check(auditor, project, output, name, args, stages):
    log = output / (name + ".log")
    resources = output / (name + ".time")
    command = ["/usr/bin/time", "-v", "-o", str(resources), *auditor.FLAGS, *args]
    stage = {"name": name, "command": command, "timeout_seconds": 300}
    stages.append(stage)
    start = time.monotonic()
    try:
        stage.update(auditor.execute(project, log, command, FAMILY_DECL, True))
        stage["declaration_axioms"] = {
            RATIO_DECL: auditor.audit_log(log, RATIO_DECL, True),
            FAMILY_DECL: stage["axioms"],
        }
    except Exception as exc:
        stage["error"] = str(exc)
        stage["timed_out"] = isinstance(exc, subprocess.TimeoutExpired)
        raise
    finally:
        stage.setdefault("elapsed_seconds", round(time.monotonic() - start, 3))
        if log.is_file():
            stage["log"] = auditor.fingerprint(log)
            print(log.read_text(errors="replace"), flush=True)
        if resources.is_file():
            stage["resources"] = auditor.fingerprint(resources)
            print(resources.read_text(errors="replace"), flush=True)


def main():
    inputs, audit_path, project, out = (Path(v).resolve() for v in sys.argv[1:])
    out.mkdir(parents=True, exist_ok=False)
    if audit_path.is_symlink() or hashlib.sha256(audit_path.read_bytes()).hexdigest() != AUDITOR_SHA:
        raise ValueError("incorrect kernel auditor")
    spec = importlib.util.spec_from_file_location("verified_auditor", audit_path)
    auditor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(auditor)
    auditor.TIMEOUT = 300
    names = [STEM + ".lean", STEM + "Guard.lean"]
    for name, expected in zip(names, [SOURCE_SHA, GUARD_SHA], strict=True):
        auditor.insist(auditor.fingerprint(inputs / name)["sha256"] == expected, f"wrong input {name}")
        auditor.insist(not (project / name).exists() and not (project / name).is_symlink(), f"expected fresh {name}")
        shutil.copyfile(inputs / name, out / name)
    guard = (out / names[1]).read_bytes()
    prefix = f"import {STEM}\n\n".encode()
    auditor.insist(guard.startswith(prefix) and (out / names[0]).read_bytes().endswith(guard[len(prefix):]),
                   "source and independent exact guard must agree")
    receipt = {"schema": "a235334-unbounded-parameter-family-v1", "declarations": [RATIO_DECL, FAMILY_DECL],
               "scope": "For t>=2 with each odd prime divisor of t congruent to 3 modulo 4, D=(6*t^2)^2, k=(6*t+24*t^3)^2+1, u=D*k, prime A and the original positive factor-pair square property imply prime Q. For every natural M some admissible t satisfies M*D<k.",
               "kernel_verified_unbounded_family_H2": False, "kernel_verified_admissible_parameter_ratios_unbounded": False,
               "infinitely_many_simultaneously_prime_normalized_pairs_proved": False, "unrestricted_H2_solved": False,
               "official_acceptance": False, "run_id": os.environ["GITHUB_RUN_ID"], "run_head": os.environ["GITHUB_SHA"],
               "source_sha256": SOURCE_SHA, "guard_sha256": GUARD_SHA, "runner": auditor.fingerprint(Path(__file__)),
               "axiom_auditor_sha256": AUDITOR_SHA, "statement_blob": "32d17c25249dd937b0095d3c7b3f06daf1cb765d",
               "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
               "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474", "stages": []}
    objdir = project / ".lake/build/lib/lean"
    objdir.mkdir(parents=True, exist_ok=True)
    created = []
    try:
        with auditor.isolate_objects(objdir, [STEM]):
            for name in names:
                with (project / name).open("xb") as dest:
                    created.append(project / name)
                    dest.write((out / name).read_bytes())
            check(auditor, project, out, "source", ["-o", f".lake/build/lib/lean/{STEM}.olean", names[0]], receipt["stages"])
            objects = auditor.required_objects(objdir, STEM)
            (out / "objects").mkdir()
            auditor.copy_objects(objdir, out / "objects", objects)
            receipt["objects"] = objects
            check(auditor, project, out, "import-guard", [names[1]], receipt["stages"])
            auditor.insist(receipt["stages"][0]["declaration_axioms"] == receipt["stages"][1]["declaration_axioms"], "axiom reports differ")
            receipt["kernel_verified_unbounded_family_H2"] = True
            receipt["kernel_verified_admissible_parameter_ratios_unbounded"] = True
    except Exception as exc:
        receipt["error"] = str(exc)
        raise
    finally:
        for path in created:
            path.unlink()
        auditor.write_json(out / "result.json", receipt)
        print(json.dumps(receipt, indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
