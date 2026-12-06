"""Recheck newer proof revisions on a runner that already has the pinned toolchain."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

def git(*args):
    return subprocess.check_output(["git", "-C", "../evidence", *args], text=True).strip()

def output(key, value):
    with open(os.environ["GITHUB_OUTPUT"], "a") as file:
        file.write(f"{key}={value}\n")

def main():
    previous, folder = sys.argv[1:]
    assert re.fullmatch(r"[0-9a-f]{40}", previous)
    root = os.environ["HELPERS"]
    branch = "refs/heads/research/math-fleet/w390"
    paths = [root + "/helpers.json", root + "/check_batch.py", root + "/W390*.lean", root + "/quantitative"]
    until = time.monotonic() + 12 * 60
    current = previous
    while time.monotonic() < until:
        refs = git("ls-remote", "--refs", "origin", branch).split()
        if len(refs) == 2 and refs[1] == branch and refs[0] != current:
            git("fetch", "--no-tags", "--depth=1", "origin", branch)
            current = git("rev-parse", "FETCH_HEAD")
            if git("diff", "--name-only", previous, current, "--", *paths):
                break
        time.sleep(30)
    else:
        output("checked", "false")
        return
    git("checkout", "--detach", current)
    assert git("rev-parse", "HEAD") == current
    project = Path("../evidence") / root
    dest = Path("../results") / folder
    subprocess.run([sys.executable, "-I", str(project / "check_batch.py"), str(project),
                    str(dest), current], check=True)
    receipt = json.loads((dest / "helper-receipt.json").read_text())
    expected_files = json.loads((project / "helpers.json").read_bytes())
    assert receipt["commit"] == current and receipt["scope"] == "all"
    assert isinstance(receipt["passed"], bool) and set(receipt["files"]) == expected_files.keys()
    output("checked", "true")
    output("revision", current)
    output("passed", str(receipt["passed"]).lower())

if __name__ == "__main__":
    main()
