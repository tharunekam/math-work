"""Run the ordinary pinned Lean kernel on the progression endpoint and support proofs."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
EXPECTED = ("supports", "prefix_shape", "right_shape")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    lean = Path(sys.argv[1]).resolve(strict=True)
    out = Path("directional-lean-results").resolve()
    out.mkdir(exist_ok=True)
    src = HERE / "DirectionalAvailability.lean"
    contents = src.read_bytes()
    fragment = (HERE / "DirectionalAvailability.leanfrag").read_bytes()
    if fragment not in contents or re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", contents):
        raise ValueError("unapproved source token or changed integration fragment")
    src_out = out / "DirectionalAvailability.lean"
    src_out.write_bytes(contents)
    version = subprocess.check_output([str(lean),"--version"],text=True).strip()
    if "4.33.1" not in version or PIN not in version:
        raise ValueError("wrong Lean release")
    command = [str(lean), "-o", "DirectionalAvailability.olean", "DirectionalAvailability.lean"]
    start = time.monotonic()
    p = subprocess.run(command,cwd=out,capture_output=True,timeout=420)
    (out / "stdout.txt").write_bytes(p.stdout)
    (out / "stderr.txt").write_bytes(p.stderr)
    stdout = p.stdout.decode("utf8")
    report = {"workflow_head": os.environ["GITHUB_SHA"], "version":version, "kernel":PIN,
              "command":command, "cwd":str(out), "source_sha256":hashlib.sha256(contents).hexdigest(),
              "exit":p.returncode,"seconds":round(time.monotonic()-start,3),"axioms":{},"accepted":False}
    for n in EXPECTED:
        q = "OMA.Erdos142P22.Erdos142Interval90.DirectionalAvailability."+n
        matches = re.findall(r"^'"+re.escape(q)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",stdout,re.M)
        if len(matches)==1:
            report["axioms"][q] = [s.strip() for s in matches[0].split(",") if s.strip()]
    report["accepted"] = (p.returncode==0 and len(report["axioms"])==len(EXPECTED)
                           and all(set(xs)<=ALLOWED for xs in report["axioms"].values()))
    (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print(stdout)
    print(p.stderr.decode("utf8"))
    print(json.dumps(report,sort_keys=True))
    return 0 if report["accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
