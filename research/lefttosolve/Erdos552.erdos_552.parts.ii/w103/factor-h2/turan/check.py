"""Compile the regular Turán proof in dependency order with the selected Lean."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


def main():
    evidence = Path(os.environ["EVIDENCE"]).resolve()
    source_dir = Path(__file__).resolve().parent
    result_dir = Path(os.environ["RESULT"]).resolve()
    build = Path(os.environ["BUILD"]).resolve()
    result_dir.mkdir(parents=True, exist_ok=True)
    build.mkdir(parents=True, exist_ok=True)
    modules = json.loads((source_dir / "modules.json").read_text())
    if os.environ.get("PIN") == "platform":
        analytic = {"RelativePrimes", "PrimeDensity", "TuranLimit", "RegularTuran", "RamseyDensity"}
        modules = {name: path for name, path in modules.items() if name not in analytic}
    if sys.argv[1:] == ["--imports"]:
        roots = set()
        for path in modules.values():
            for declaration in (evidence / path).read_text().splitlines():
                if declaration.startswith("import Mathlib."):
                    root = declaration.split()[1]
                    if not re.fullmatch(r"Mathlib[.][A-Za-z0-9_.]+", root):
                        raise ValueError(root)
                    roots.add(root.replace(".", "/") + ".lean")
        for root in sorted(roots):
            print(root)
        return 0
    failure = False
    records = []
    disallowed = re.compile(r"\bsorryAx\b|declaration uses 'sorry'|: error:")
    for name, path in modules.items():
        original = (evidence / path).resolve()
        if not original.is_relative_to(evidence) or original.stem != name:
            raise ValueError(f"Invalid source path for {name}")
        local_source = Path(f"{name}.lean")
        if local_source.exists():
            raise FileExistsError(local_source)
        shutil.copyfile(original, local_source)
        digest = hashlib.sha256(local_source.read_bytes()).hexdigest()
        command = ["lean", "-j1", "-o", str(build / f"{name}.olean"), str(local_source)]
        proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = proc.stdout.decode(errors="replace")
        (result_dir / f"{name}.log").write_text(log)
        axiom_reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
        unexpected = sorted({a.strip() for line in axiom_reports for a in line.split(",")
                             if a.strip() not in {"propext", "Classical.choice", "Quot.sound"}})
        passed = proc.returncode == 0 and not disallowed.search(log) and not unexpected
        records.append(dict(module=name, source=path, sha256=digest, command=command,
                            exit_code=proc.returncode, unexpected_axioms=unexpected, passed=bool(passed)))
        (result_dir / "modules.json").write_text(json.dumps(records, indent=2) + "\n")
        print(f"{name}: {'passed' if passed else 'FAILED'}", flush=True)
        print(log, flush=True)
        failure |= not passed
    return int(failure)


if __name__ == "__main__":
    sys.exit(main())
