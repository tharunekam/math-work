"""Rebuild the original graph proof using the PNT project's platform-version prime theorem."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile


HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "turan/verified-47514998350/regular-turan-proof.tar.gz"
DIGEST = "af0479467c1e98a0d005b847fab816337673765bc1a092254d73508ad5579942"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
TARGET = "Ramsey552.RegularTuran.ratio_tends_to_one"
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def prepare(archive, adapter, build):
    if sha256(archive.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Graph proof archive digest mismatch")
    modules = []
    processed = set()
    with tarfile.open(archive) as files:
        original = json.load(files.extractfile("verdict.json"))
        if original["target"] != TARGET or len(original["dependencies"]) != 50:
            raise ValueError("Unexpected original theorem or dependency count")
        for name, binding in original["dependencies"].items():
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
                raise ValueError(name)
            src = files.extractfile(f"sources/{name}.lean").read()
            if sha256(src).hexdigest() != binding["source_sha256"]:
                raise ValueError(f"Original source mismatch in {name}")
            if not set(binding["local_imports"]) <= processed:
                raise ValueError(f"Unbuilt dependency in {name}")
            selected = adapter.read_bytes() if name == "RelativePrimes" else src
            (build / f"{name}.lean").write_bytes(selected)
            modules.append({"module": name, "sha256": sha256(selected).hexdigest(),
                            "original_sha256": binding["source_sha256"]})
            processed.add(name)
    return modules


def check(lean, build, env, result, name, args, expected):
    proc = subprocess.run([lean, "-j1", *args], cwd=build, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    (result / f"{name}.log").write_bytes(proc.stdout)
    log = proc.stdout.decode(errors="replace")
    reports = {decl: sorted(a.strip() for a in axioms.split(",") if a.strip())
               for decl, axioms in AXIOMS.findall(log)}
    foreign_axioms = {a for names in reports.values() for a in names} - PERMITTED
    passed = (proc.returncode == 0 and not foreign_axioms and set(expected) <= reports.keys()
              and not re.search(r"\bsorryAx\b|declaration uses 'sorry'|: error:", log))
    row = {"exit": proc.returncode, "passed": passed, "axiom_reports": reports,
           "log_sha256": sha256(proc.stdout).hexdigest(), "warnings": log.count("warning:")}
    if not passed:
        print(log, flush=True)
    return row


def main():
    result = Path(os.environ["RESULT"]).resolve()
    build = Path(os.environ["BUILD"]).resolve()
    build.mkdir(parents=True, exist_ok=False)
    result.mkdir(parents=True, exist_ok=True)
    modules = prepare(ARCHIVE, HERE / "RelativePrimes.lean", build)
    project = Path.cwd()
    lean = subprocess.check_output(["elan", "which", "lean"], text=True).strip()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    resolved = [str((project / p).resolve()) for p in paths.split(os.pathsep) if p]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(build), *resolved])}
    records = []

    def record(row):
        records.append(row)
        (result / "modules.json").write_text(json.dumps(records, indent=2) + "\n")
        if not row["passed"]:
            sys.exit(1)

    prime_test = build / "ExternalPrime.lean"
    prime_test.write_text("import PrimeNumberTheoremAnd.Consequences\n#print axioms prime_between\n")
    record({"module": "ExternalPrime", **check(lean, build, env, result, "ExternalPrime",
                                              [prime_test.name], ["prime_between"])})
    for item in modules:
        name = item["module"]
        obj = f"{name}.olean"
        row = check(lean, build, env, result, name, ["-o", obj, f"{name}.lean"],
                    [TARGET] if name == "RegularTuran" else [])
        if row["passed"] and (not (build / obj).exists() or (build / obj).stat().st_size == 0):
            raise ValueError(f"Missing Lean object for {name}")
        record({**item, **row})
        print(name, flush=True)
    names = ["prime_between", "Ramsey552.RelativePrimes.intervals", TARGET]
    audit = build / "Reimport.lean"
    audit.write_text("import RegularTuran\n" + "".join(f"#print axioms {n}\n" for n in names))
    record({"module": "Reimport", **check(lean, build, env, result, "Reimport", [audit.name], names)})


if __name__ == "__main__":
    main()
