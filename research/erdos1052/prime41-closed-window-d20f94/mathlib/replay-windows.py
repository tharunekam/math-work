"""Replay seven source modules and audit the twenty named prime-41 declarations on Windows."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time


AREA = Path("research/erdos1052/prime41-closed-window-d20f94")
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULES = {
    "CertifiedLogRotation": ("", "unshifted_avoids shifted_avoids remainder_guards unshifted_first_hit shifted_first_hit"),
    "Prime41LogEnclosuresPowers": ("", "pow_cell_41 pow_cell_5 pow_cell_cap"),
    "Prime41LogEnclosuresEndpoints": ("", "endpoint_one endpoint_five"),
    "Prime41LogPowerEliminators": ("mathlib", "use_pow_cell_41 use_pow_cell_5 use_pow_cell_cap"),
    "Prime41LogEnclosuresBridge": ("mathlib", "log_cell_of_powers"),
    "Prime41LogEnclosures": ("mathlib", "cell_41 cell_5 cell_cap"),
    "Prime41LogEnclosuresRotation": ("mathlib", "lower_endpoint_log unshifted_euler_exclusion shifted_euler_exclusion"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PATTERN = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])")


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True, encoding="utf-8").strip()


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def full_names():
    for module, (_, names) in MODULES.items():
        namespace = "CertifiedLogRotation" if module == "CertifiedLogRotation" else "Prime41LogEnclosures"
        for name in names.split():
            yield f"Erdos1052.{namespace}.{name}"


def audit_axioms(output, expected):
    lines = output.splitlines()
    if len(expected) != 20 or len(set(expected)) != 20 or len(lines) != len(expected):
        raise ValueError(f"Expected twenty named axiom reports, received {len(lines)}")
    axioms = {}
    for name, line in zip(expected, lines):
        match = PATTERN.fullmatch(line)
        if match is None or match[1] != name:
            raise ValueError(f"Unexpected axiom report for {name}: {line}")
        values = match[2].split(", ") if match[2] else []
        if set(values) - ALLOWED:
            raise ValueError(f"Unexpected axiom for {name}: {values}")
        axioms[name] = values
    return axioms


def main():
    root = Path.cwd().resolve()
    candidate, formal, result = (root / n for n in ("candidate", "formal", "result"))
    result.mkdir(exist_ok=True)
    sources, objects = result / "sources", result / "objects"
    sources.mkdir()
    objects.mkdir()
    build = Path(tempfile.mkdtemp(prefix="p41-", dir=os.environ["RUNNER_TEMP"]))
    report = {"complete": False, "platform": platform.platform(), "build": str(build), "modules": {}, "commands": {}}
    receipt = result / "replay.json"

    def run(label, command, env):
        command = [str(x) for x in command]
        log = result / (label + ".log")
        row = {"command": command, "cwd": str(build)}
        report["commands"][label] = row
        save(receipt, report)
        started = time.monotonic()
        try:
            print("Starting", label, flush=True)
            with log.open("wb") as stream:
                completed = subprocess.run(command, cwd=build, env=env, stdout=stream,
                                           stderr=subprocess.STDOUT, timeout=1800)
            row["exit"] = completed.returncode
        except subprocess.TimeoutExpired:
            row["timeout_seconds"] = 1800
            raise
        finally:
            row["seconds"] = round(time.monotonic() - started, 3)
            if log.exists():
                row["log_sha256"] = sha256(log.read_bytes()).hexdigest()
                print(log.read_text(encoding="utf-8", errors="replace"), end="", flush=True)
            save(receipt, report)
        if completed.returncode:
            raise RuntimeError(f"{label} exited {completed.returncode}")
        print("Accepted", label, flush=True)

    try:
        head = git(candidate, "rev-parse", "HEAD")
        if head != os.environ["GITHUB_SHA"]:
            raise ValueError("Candidate checkout differs from workflow head")
        report["candidate_commit"] = head
        tools = Path(os.environ["GRAPH_LEAN_BIN"]).resolve()
        lean, lake, checker = (tools / n for n in ("lean.exe", "lake.exe", "leanchecker.exe"))
        if not all(p.is_file() for p in (lean, lake, checker)):
            raise FileNotFoundError(f"Missing native Lean tool under {tools}")
        env = dict(os.environ)
        env["PATH"] = str(tools) + os.pathsep + env["PATH"]
        version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
        if "version 4.33.1" not in version or LEAN not in version or os.name != "nt":
            raise ValueError(f"Unexpected native compiler: {version}")
        if git(formal, "rev-parse", "HEAD") != FORMAL or git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != MATHLIB:
            raise ValueError("Formal-conjectures or Mathlib pin differs")
        report.update(lean=version, formal_commit=FORMAL, mathlib_commit=MATHLIB)
        search = subprocess.check_output([lake, "env", sys.executable, "-I", "-c",
                                          "import os; print(os.environ['LEAN_PATH'])"],
                                         cwd=formal, env=env, text=True, encoding="utf-8").strip()
        dirs = [(formal / p).resolve() for p in search.split(os.pathsep) if p]
        if not any((p / "Mathlib/Analysis/SpecialFunctions/Log/Basic.olean").is_file() for p in dirs):
            raise FileNotFoundError("Pinned logarithm module is absent from the native Lake path")
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build, *dirs])
        report["package_search_paths"] = [str(p) for p in dirs]
        expected = list(full_names())
        for name, (folder, _) in MODULES.items():
            path = AREA / folder / (name + ".lean")
            data = (candidate / path).read_bytes()
            blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            if git(candidate, "rev-parse", "HEAD:" + path.as_posix()) != blob:
                raise ValueError(f"Checkout transformed source bytes for {path}")
            (build / path.name).write_bytes(data)
            (sources / path.name).write_bytes(data)
            report["modules"][name] = {"path": path.as_posix(), "git_blob": blob, "source_sha256": sha256(data).hexdigest()}
        save(receipt, report)
        for name in MODULES:
            run(name + ".compile", [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                                    "--root=.", "-o", name + ".olean", name + ".lean"], env)
            principal = build / (name + ".olean")
            if not principal.is_file() or principal.stat().st_size == 0:
                raise FileNotFoundError(principal)
            signed = {}
            for output in sorted([*build.glob(name + ".olean*"), *build.glob(name + ".ir*")]):
                signed[output.name] = sha256(output.read_bytes()).hexdigest()
                shutil.copyfile(output, objects / output.name)
            report["modules"][name]["objects_sha256"] = signed
            save(receipt, report)
            run(name + ".kernel", [checker, "-v", name], env)
        audit = "\n".join([*("import " + n for n in MODULES), "", "set_option format.width 1200",
                           *("#print axioms " + n for n in expected), ""])
        audit_path = build / "Prime41ReplayAudit.lean"
        audit_path.write_text(audit, encoding="utf-8", newline="\n")
        shutil.copyfile(audit_path, sources / audit_path.name)
        run("named-axioms", [lean, "-j1", "-DwarningAsError=true", "--root=.", audit_path.name], env)
        report["axioms"] = audit_axioms((result / "named-axioms.log").read_text(encoding="utf-8"), expected)
        report["complete"] = True
    except Exception as error:
        report["error"] = f"{type(error).__name__}: {error}"
        raise
    finally:
        save(receipt, report)


if __name__ == "__main__":
    main()
