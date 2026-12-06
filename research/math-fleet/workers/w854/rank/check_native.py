"""Compile and record the exact forward-rank certificate and its four largest-region controls."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

BASIC = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "SegmentDonor": [],
    "SegmentRanks": ["ForwardRanks854." + name for name in ("step", "verify_correct", "prime_equation")],
    **{f"Calibration{i}": [f"ForwardRanks854.Table.calibration{i}"] for i in (0, 100, 282, 562)},
    "RankTable": ["ForwardRanks854.Table." + name for name in
                  ("q16_183", "q17_169", "q18_234", "q19_231")],
}


def main():
    output = Path(sys.argv[1]).resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(Path.cwd()), env.get("LEAN_PATH", "")])
    summary = {"source_commit": os.environ["SOURCE_COMMIT"], "formal_conjectures": os.environ["FCPIN"],
               "mathlib": os.environ["MATHPIN"], "toolchain_sha256": os.environ["LEAN_ARCHIVE_SHA"],
               "lean": subprocess.check_output(["lean", "--version"], text=True).strip(), "modules": []}
    selected = sys.argv[2:] or list(TARGETS)
    for module in selected:
        declarations = TARGETS[module]
        source = Path(module + ".lean")
        strict = [] if module == "SegmentDonor" else ["-DwarningAsError=true"]
        cmd = ["lean", "-j1", "-M", "5200", *strict, "-o", module + ".olean", str(source)]
        start = time.monotonic()
        with (output / (module + ".stdout")).open("wb") as out, (output / (module + ".stderr")).open("wb") as err:
            rc = subprocess.run(cmd, env=env, stdout=out, stderr=err, check=False).returncode
        stdout = (output / (module + ".stdout")).read_text(encoding="utf-8", errors="replace")
        stderr = (output / (module + ".stderr")).read_text(encoding="utf-8", errors="replace")
        print(stdout if len(stdout) <= 30000 else stdout[:14000] + "\n...full transcript in artifact...\n" + stdout[-14000:], flush=True)
        print(stderr, file=sys.stderr, flush=True)
        record = {"module": module, "command": cmd, "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                  "exit": rc, "seconds": round(time.monotonic() - start, 2), "axioms": {}}
        summary["modules"].append(record)
        (output / "receipt.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        if rc:
            return rc
        for name in declarations:
            match = re.search(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^]]*)\]", stdout)
            if match:
                axioms = {i.strip() for i in match[1].split(",") if i.strip()}
            elif f"'{name}' does not depend on any axioms" in stdout:
                axioms = set()
            else:
                raise ValueError(f"missing axiom report for {name}")
            if not axioms <= BASIC:
                raise ValueError(f"unexpected axioms for {name}: {sorted(axioms - BASIC)}")
            record["axioms"][name] = sorted(axioms)
        (output / "receipt.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
