"""Compile the pinned registration and audit every declared research lemma."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command):
    result = subprocess.run(command, capture_output=True, text=True, encoding="utf-8")
    return {"command": command, "exit_code": result.returncode,
            "stdout": result.stdout, "stderr": result.stderr}


def has_warning(command):
    return any(re.search(r"\bwarning(?:\([^\r\n)]*\))?:", command[stream])
               for stream in ("stdout", "stderr"))


def write_partial(output, result):
    temp = output / "partial-receipt.tmp"
    temp.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temp.replace(output / "partial-receipt.json")


def report_module(output, result, worker, name, row):
    write_partial(output, result)
    print("W863_MODULE " + json.dumps(
        {"worker": worker, "module": name, **row},
        ensure_ascii=True, separators=(",", ":")), flush=True)


def verify():
    source, registration, output, worker = sys.argv[1:]
    source, registration, output = (Path(p).resolve() for p in (source, registration, output))
    output.mkdir(parents=True, exist_ok=True)
    if digest(registration) != "6954a057e3d9887865477bcf824615de844795b7ee87f69b761aa3e11f847ced":
        raise ValueError("Registered statement differs from the claimed source")
    modules = json.loads((source / "modules.json").read_text(encoding="utf-8"))
    if not modules or set(modules) != {p.stem for p in source.glob("W863*.lean")}:
        raise ValueError("The manifest must cover every worker Lean module")
    seen = set()
    for name, decls in modules.items():
        imports = re.findall(r"^import (W863[A-Za-z0-9]+)\s*$",
                             (source / (name + ".lean")).read_text(encoding="utf-8"), flags=re.MULTILINE)
        # Extracted ordinary modules retain their original public Lean namespaces.
        module_source = (source / (name + ".lean")).read_text(encoding="utf-8")
        declared_roots = re.findall(r"^namespace (W863[A-Za-z0-9]+)(?=\.|\s*$)", module_source, re.MULTILINE)
        namespaces = {name, *imports, *declared_roots}
        if (not re.fullmatch(r"W863[A-Za-z0-9]+", name) or not decls
                or len(set(decls)) != len(decls)
                or any(not re.fullmatch(r"W863[A-Za-z0-9]+(?:\.[^\W\d][\w']*)+", d)
                       or d.split(".", 1)[0] not in namespaces or d in seen for d in decls)):
            raise ValueError(f"Invalid audit manifest for {name}")
        seen.update(decls)

    target = Path("OMAStatements/S_wp_hodge_conjecture.lean")
    target.parent.mkdir(exist_ok=True)
    shutil.copyfile(registration, target)
    lib = Path(".lake/build/lib/lean")
    (lib / "OMAStatements").mkdir(parents=True, exist_ok=True)
    result = {"scope": "research helpers for wp-hodge-conjecture", "worker": worker,
              "upstream": os.environ["UPSTREAM"], "formal": os.environ["FORMAL"],
              "mathlib": os.environ["MATHLIB"], "lean": run(["lean", "--version"]),
              "statement_sha256": digest(target), "modules": {}}
    result["registration"] = run(["lake", "env", "lean", "-o",
                                  str(lib / target.with_suffix(".olean")), str(target)])
    good = result["lean"]["exit_code"] == 0 and result["registration"]["exit_code"] == 0
    if good:
        accepted = registration.parent.parent / "reductions/wp-hodge-conjecture.R1.lean"
        if digest(accepted) != "d943b5a12d364701744cd963ee8e93a22e2beb9cd5761640a8384222dc0cd55f":
            raise ValueError("Canonical root reduction differs from claim")
        reduction = Path("OMAReductions/R_wp_hodge_conjecture_R1.lean")
        reduction.parent.mkdir(exist_ok=True)
        (lib / "OMAReductions").mkdir(parents=True, exist_ok=True)
        shutil.copyfile(accepted, reduction)
        result["root_reduction_sha256"] = digest(reduction)
        result["root_reduction"] = run(["lake", "env", "lean", "-o",
                                        str(lib / reduction.with_suffix(".olean")), str(reduction)])
        good = result["root_reduction"]["exit_code"] == 0
    if good and "W863OrdinarySupport" in modules:
        accepted = registration.parent.parent / "reductions/wp-hodge-conjecture.R2.lean"
        if digest(accepted) != "717133331f4f73d3f34f15bb877cfcd1098f8f18aeccf99904e486603ba42d5c":
            raise ValueError("Canonical ordinary support reduction differs from the registered R2")
        reduction = Path("OMAReductions/R_wp_hodge_conjecture_R2.lean")
        shutil.copyfile(accepted, reduction)
        result["ordinary_reduction_sha256"] = digest(reduction)
        result["ordinary_reduction"] = run(["lake", "env", "lean", "-o",
                                            str(lib / reduction.with_suffix(".olean")), str(reduction)])
        good = result["ordinary_reduction"]["exit_code"] == 0
    if good:
        for name, decls in modules.items():
            module = Path(name + ".lean")
            shutil.copyfile(source / module, module)
            imports = re.findall(r"^import (W863[A-Za-z0-9]+)\s*$",
                                 module.read_text(encoding="utf-8"), flags=re.MULTILINE)
            missing = [dep for dep in imports if dep not in result["modules"]]
            if missing:
                raise ValueError(f"{name} precedes its worker dependencies: {missing}")
            row = {"sha256": digest(module), "declarations": decls, "imports": imports,
                   "axioms": {}, "object_ready": False, "passed": False}
            result["modules"][name] = row
            blocked = [dep for dep in imports if not result["modules"][dep]["object_ready"]]
            if blocked:
                row["blocked_by"] = blocked
                good = False
                report_module(output, result, worker, name, row)
                continue
            unverified = [dep for dep in imports if not result["modules"][dep]["passed"]]
            if unverified:
                row["unverified_imports"] = unverified
            output_object = lib / (name + ".olean")
            output_object.unlink(missing_ok=True)
            compiled = run(["lake", "env", "lean", "-o", str(output_object), str(module)])
            row["compile"] = compiled
            row["object_ready"] = compiled["exit_code"] == 0 and output_object.is_file()
            if not row["object_ready"] or has_warning(compiled):
                good = False
                # Diagnostic evidence only: never override the strict verdict or
                # replace the original object. Compare exact default options
                # under serial JSON elaboration, then expose implicit binders.
                if name == "W863DegreeZero":
                    row["diagnostic_serial"] = run(
                        ["lake", "env", "lean", "-j1", "--json", str(module)])
                    row["diagnostic_serial_no_auto_implicit"] = run(
                        ["lake", "env", "lean", "-j1", "-DautoImplicit=false",
                         "--json", str(module)])
                    if row["object_ready"]:
                        diagnostic_audit = Path("W863DegreeZeroDiagnosticAudit.lean")
                        diagnostic_audit.write_text(
                            "import " + name + "\n" + "".join(
                                "#print axioms " + d + "\n" for d in decls),
                            encoding="utf-8")
                        row["diagnostic_original_object_axioms"] = run(
                            ["lake", "env", "lean", "-j1", "--json",
                             str(diagnostic_audit)])
                report_module(output, result, worker, name, row)
                continue
            audit = Path("W863Audit.lean")
            audit.write_text("import " + name + "\n" + "".join(
                "#print axioms " + d + "\n" for d in decls),
                             encoding="utf-8")
            reply = run(["lake", "env", "lean", str(audit)])
            row["audit"] = reply
            # Lean may wrap a long axiom list. Only complete, anchored reports count.
            reports = re.finditer(
                r"^'([^\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
                reply["stdout"], re.MULTILINE)
            repeated = set()
            for match in reports:
                if match[1] in row["axioms"]:
                    repeated.add(match[1])
                row["axioms"][match[1]] = [a.strip() for a in (match[2] or "").split(",") if a.strip()]
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            if repeated:
                row["duplicate_reports"] = sorted(repeated)
            row["passed"] = (not unverified and not repeated and reply["exit_code"] == 0
                             and not has_warning(reply) and set(row["axioms"]) == set(decls)
                             and all(set(a) <= allowed for a in row["axioms"].values()))
            good &= row["passed"]
            report_module(output, result, worker, name, row)
    result["passed"] = good and len(result["modules"]) == len(modules)
    (output / "receipt.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                                         encoding="utf-8")
    print("W863_RECEIPT " + json.dumps(result, ensure_ascii=True, separators=(",", ":")))
    return result["passed"]


if __name__ == "__main__":
    raise SystemExit(0 if verify() else 1)
