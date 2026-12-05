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
        passed = proc.returncode == 0 and not disallowed.search(log)
        records.append(dict(module=name, source=path, sha256=digest, command=command,
                            exit_code=proc.returncode, passed=bool(passed)))
        (result_dir / "modules.json").write_text(json.dumps(records, indent=2) + "\n")
        print(f"{name}: {'passed' if passed else 'FAILED'}", flush=True)
        print(log, flush=True)
        failure |= not passed
    return int(failure)


if __name__ == "__main__":
    sys.exit(main())
