"""Record independent stock-kernel proofs and timings for both distance-six row tables."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(folder):
    folder = folder.resolve()
    version = subprocess.check_output(["lean", "--version"]).decode().strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("the release does not match pinned Lean")
    env = dict(os.environ)
    env["LEAN_PATH"] = str(folder)
    reports = []
    for name, declaration in [("BlockData", None), ("OriginalLookup", "checkedOriginal"),
                              ("ReducedLookup", "checkedReduced")]:
        logfile = folder / (name+".log")
        command = ["lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean"]
        start = time.monotonic()
        with logfile.open("wb") as out:
            try:
                result = subprocess.run(command, cwd=folder, env=env, stdout=out,
                                        stderr=subprocess.STDOUT, timeout=900)
                code = result.returncode
            except subprocess.TimeoutExpired:
                code = 124
        elapsed = time.monotonic() - start
        raw = logfile.read_text(encoding="utf-8", errors="replace")
        obj = folder / (name+".olean")
        verified = None
        if declaration:
            theorem = "W402BlockBench." + declaration
            match = re.search(r"'" + re.escape(theorem) +
                              r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", raw)
            if match:
                verified = [x.strip() for x in (match.group(1) or "").split(",") if x.strip()]
        accepted = (code == 0 and obj.is_file()
                    and (not declaration or verified is not None
                         and set(verified) <= {"propext", "Classical.choice", "Quot.sound"}))
        row = {"module":name, "source_commit":os.environ["GITHUB_SHA"], "source_sha256":digest(folder/(name+".lean")),
               "command":command, "lean_version":version, "exit":code, "seconds":elapsed,
               "stdout_sha256":digest(logfile), "axioms":verified, "accepted":accepted,
               "olean_sha256":digest(obj) if obj.is_file() else None}
        (folder / (name+".json")).write_text(json.dumps(row, indent=2)+"\n", encoding="utf-8")
        print("W402_BLOCK_WORDS " + json.dumps(row), flush=True)
        print(raw, flush=True)
        reports.append(row)
        if name == "BlockData" and not accepted:
            break
    return 0 if len(reports) == 3 and all(r["accepted"] for r in reports) else 1


if __name__ == "__main__":
    raise SystemExit(main(Path(sys.argv[1])))
