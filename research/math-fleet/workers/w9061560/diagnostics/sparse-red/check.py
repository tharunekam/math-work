"""Measure the original checker and sparse red propagation on the same real masks."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

def require(value,msg):
    if not value:
        raise ValueError(msg)

def main():
    folder = Path(__file__).resolve().parent
    worker = folder.parent.parent
    release = json.loads((folder / "release.json").read_bytes())
    original = worker / "diagnostics" / "direct-whole" / release["upstream_path"]
    candidate = folder / release["upstream_path"]
    terminal = worker / "native-kernel" / "compact-terminal-profiles" / "GreenTerminalProfiles.lean"
    digest = lambda b: hashlib.sha256(b).hexdigest()
    for name, sha in release["programs"].items():
        require(digest((folder/name).read_bytes()) == sha, "Source changed " + name)
    work = Path("guard-work").resolve()
    receipts = Path("guard-receipts").resolve()
    receipts.mkdir()
    subprocess.run(["node", str(folder/"extract.cjs"), str(original), str(candidate), str(terminal), str(work)],
                   check=True)
    revision = subprocess.check_output(["lean", "--githash"],text=True).strip()
    require(revision == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6", "Lean compiler changed")
    version = subprocess.check_output(["lean", "--version"],text=True).strip()
    require("version 4.33.1," in version,"Compiler version")
    pattern = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
    reports = {}
    for module,kind in [("SparseGuards","sparse"),("OriginalGuards","original")]:
        path = work/(module+".lean")
        command = ["lean", "-j1", "-DwarningAsError=true", "-o", module+".olean", path.name]
        txt = path.read_text()
        required = {f"OMA.W315FirstRed.{kind}_guard_{n}" for n in (0,55,221)}
        if kind == "sparse":
            required.add("OMA.W315FirstRed.sparse_blue_geometry")
        require(re.findall(r"(?m)^#print axioms (\S+)$",txt) and
                set(re.findall(r"(?m)^#print axioms (\S+)$",txt)) == required,"Missing targeted theorem")
        start = time.monotonic()
        try:
            proc = subprocess.run(command, cwd=work, env=dict(os.environ,LEAN_PATH=str(work)),
                                  capture_output=True,timeout=2400)
            code,out,err = proc.returncode,proc.stdout,proc.stderr
        except subprocess.TimeoutExpired as ex:
            code,out,err = 124,ex.stdout or b"",ex.stderr or b""
        result = dict(module=module,compiler=version,compiler_revision=revision,
                      source_sha256=digest(path.read_bytes()),command=command,exit_status=code,
                      seconds=time.monotonic()-start,stdout=out.decode("utf8"),stderr=err.decode("utf8"))
        receipts.joinpath(module+".json").write_text(json.dumps(result,indent=2)+"\n")
        print(json.dumps(result),flush=True)
        require(code == 0 and not err.strip(), module + ": original compiler failed")
        matches=list(pattern.finditer(result["stdout"]))
        got={m[1]:[x.strip() for x in (m[2] or "").split(",") if x.strip()] for m in matches}
        require(not pattern.sub("",result["stdout"]).strip() and set(got)==required and len(matches)==len(got)
                and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in got.values()),
                "Incomplete or unexpected diagnostic "+module)
        result.update(axioms=got,olean_sha256=digest((work/(module+".olean")).read_bytes()))
        receipts.joinpath(module+".json").write_text(json.dumps(result,indent=2)+"\n")
        reports[module]=result
    receipt={"status":"PASSED","github_sha":os.environ["GITHUB_SHA"],"actual_guard_indices":[0,55,221],
             "sparse_to_original_seconds_ratio":reports["SparseGuards"]["seconds"]/reports["OriginalGuards"]["seconds"],
             "accepted_modules":{k:v["olean_sha256"] for k,v in reports.items()}}
    (receipts/"summary.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    main()
