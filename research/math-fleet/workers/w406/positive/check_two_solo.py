"""Apply upstream's actual solo retry to two previously cgroup-killed, exact registered proofs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from check_bounded import THIRD, check, git, save, stage


def main(workspace):
    results = workspace / "results"
    canonical = workspace / "canonical"
    archive = workspace / "retained"
    archive.mkdir(exist_ok=False)
    common = archive / "environment"
    results.rename(common)
    outcomes = []
    for leaf in ("H3", "H1"):
        mode = "prime61-" + leaf.lower()
        os.environ["MODE"] = mode
        os.environ["PROOF"] = "proofs/" + THIRD + "." + leaf + ".lean"
        if git(canonical, "status", "--porcelain"):
            raise ValueError("the private canonical checker checkout has unexpected changes")
        subprocess.run(["git", "switch", "--detach", os.environ["BASE"]], cwd=canonical, check=True)
        shutil.copytree(common, results, ignore=shutil.ignore_patterns("cache.log"))
        stage(workspace)
        if not (common / "original-imports" / "builds.json").is_file():
            warm = workspace / "work/research/math-fleet/workers/w406/positive/fallback/warm_imports.py"
            subprocess.run([sys.executable, str(warm), str(workspace)], check=True)
            shutil.copytree(results / "original-imports", common / "original-imports")
        # Every file gets the ordinary stock sandbox, in its own cgroup, without overlapping the other file.
        try:
            check(workspace, work_name=mode)
        except SystemExit as result:
            status = result.code
        else:
            raise RuntimeError("official checker driver did not return a result")
        verdict = json.loads((results / "verdict.json").read_text())
        outcomes.append({"file": os.environ["PROOF"], "mode": mode, "status": status, "verdict": verdict})
        save(workspace)
        results.rename(archive / mode)
    (archive / "two-verdicts.json").write_text(json.dumps(outcomes, indent=2) + "\n")
    return int(any(item["status"] != 0 for item in outcomes))


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]).resolve()))
