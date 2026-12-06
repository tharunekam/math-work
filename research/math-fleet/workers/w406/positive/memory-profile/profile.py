"""Localize a resource failure on the exact privately staged proof; never a stock verdict."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

def main():
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    here = Path(__file__).resolve().parent
    formal = workspace / "formal"
    results = workspace / "results"
    manifest = json.loads((here / "input.json").read_text())
    source = (workspace / "original" / manifest["source"]["source_path"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == manifest["source"]["sha256"]
    lines = source.decode("utf-8").splitlines(keepends=True)
    marker_indices = set()
    for i, raw in enumerate(lines):
        line = raw.rstrip()
        # Each chosen position is immediately before a standalone command or
        # its leading options. The progress log records entry, not completion.
        if (line.startswith("namespace MathFleet.") or line.startswith("end MathFleet.") or
            re.match(r"private def (?:s\d+|cut\d+|checked\d+|factors|encoded)\b", line) or
            re.match(r"private (?:lemma|theorem) (?:prim_eq|mersenne_table|v\d+)\b", line)):
            j = i
            while j > 0 and lines[j-1].startswith("set_option "):
                j -= 1
            marker_indices.add(j)
    output = []
    markers = []
    progress = results / "declarations.jsonl"
    for i, line in enumerate(lines):
        if i in marker_indices:
            label = line.strip().split(":")[0][:100]
            marker = {"source_line": i+1, "entry": label}
            markers.append(marker)
            payload = json.dumps(json.dumps(marker, ensure_ascii=True) + "\n")
            filename = json.dumps(str(progress))
            output.append("run_cmd do\n  IO.FS.withFile " + filename +
                " IO.FS.Mode.append fun h => do\n    h.putStr " + payload +
                "\n    h.flush\n\n")
        output.append(line)
    instrumented = formal / "ProfileFinite43.lean"
    instrumented.write_text("".join(output), encoding="utf-8")
    (results / "markers.json").write_text(json.dumps(markers, indent=2)+"\n")
    # Preserve the exact toolchain environment and run as the unprivileged
    # runner. Only the diagnostic process is charged to this cgroup.
    command = ["sudo","systemd-run","--quiet","--wait","--pipe","--service-type=exec",
               "--uid",str(os.getuid()),"--gid",str(os.getgid()),"--working-directory",str(formal),
               "--property=MemoryMax=6G","--property=MemorySwapMax=0",
               "--property=RuntimeMaxSec=240","--unit=w406-proof-profile-"+os.environ["GITHUB_RUN_ID"],
               "/usr/bin/env", "HOME="+os.environ["HOME"], "PATH="+os.environ["PATH"],
               "ELAN_HOME="+os.environ["ELAN_HOME"], "lake","env","lean","--json",instrumented.name]
    with (results / "private-profile.log").open("wb") as log:
        run = subprocess.run(command, cwd=formal, stdout=log, stderr=subprocess.STDOUT, timeout=300)
    unit = "w406-proof-profile-"+os.environ["GITHUB_RUN_ID"]+".service"
    journal = subprocess.run(["journalctl","-u",unit,"--no-pager","-n","30"],capture_output=True,text=True)
    (results / "profile-journal.txt").write_text(journal.stdout+journal.stderr)
    entries = [json.loads(x) for x in progress.read_text().splitlines()] if progress.exists() else []
    summary = {"kind":"PRIVATE_RESOURCE_DIAGNOSTIC", "input":manifest["source"], "command":command,
               "checker_equivalence":False, "exit":run.returncode, "markers":len(markers),
               "entered":len(entries),"last_entries":entries[-10:],"journal":journal.stdout[-3000:],
               "log_tail":(results/"private-profile.log").read_text(errors="replace")[-2000:]}
    (results/"diagnosis.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,indent=2),flush=True)
    if not entries:
        raise RuntimeError("The private instrumented Lean source did not reach its first marker")

if __name__ == "__main__":
    main()
