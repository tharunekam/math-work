"""Independent component-only verification of 49 concrete chunk theorems and their join."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

HERE = Path(__file__).resolve().parent
OUT = Path(os.environ["GITHUB_WORKSPACE"]) / "evidence"
OUT.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(HERE))
modules = ["ChunkCore"] + ["Block" + str(i) for i in range(49)] + ["Symbolic", "Bridge"]
source_event = os.environ["GITHUB_SHA"]
result = {"event_commit": source_event, "session_id": "sess-20261210-0027-b95b",
          "scope": "Init-only canonical numeric projection with independently checked chunks and a symbolic join.",
          "registered_H2_accepted": False, "component_accepted": False, "checks": []}


def fingerprint(p):
    data = p.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "blob": hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()}


def persist():
    (OUT / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=HERE, text=True).strip()


require(git("rev-parse", "HEAD") == source_event, "event does not match checkout")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
require("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, "wrong Lean release")
result["lean_version"] = version
prior = json.loads((HERE / "individual-receipts.json").read_bytes())
bound = {row["module"]: row["source_sha256"] for row in [prior["core"], *prior["blocks"]]}
require(len(bound) == 50, "expected one core plus 49 individual blocks")
prefix = git("rev-parse", "--show-prefix")
for name in modules:
    src, obj = HERE / (name + ".lean"), HERE / (name + ".olean")
    fp = fingerprint(src)
    require(fp["blob"] == git("rev-parse", "HEAD:" + prefix + src.name), "worktree source mismatch: " + name)
    if name in bound:
        require(fp["sha256"] == bound[name], "historical source drift: " + name)
    row = {"module": name, "source": fp, "checks": [], "accepted": False}
    result["checks"].append(row)
    persist()
    for command in [
        ["lean", "--root=.", "-j1", "-s65536", "-M3500", "-DElab.async=false",
         "-DwarningAsError=true", "-o", obj.name, src.name],
        ["leanchecker", "-v", name],
    ]:
        t = time.monotonic()
        p = subprocess.run(command, cwd=HERE, env=env, capture_output=True,
                           text=True, timeout=200, stdin=subprocess.DEVNULL)
        elapsed = time.monotonic() - t
        row["checks"].append({"command": command, "exit_code": p.returncode,
                              "seconds": elapsed, "stdout": p.stdout, "stderr": p.stderr,
                              "cumulative_child_peak_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss})
        persist()
        print(name, command[0], p.returncode, round(elapsed, 3), p.stdout[-1000:], p.stderr[-1000:], flush=True)
        require(p.returncode == 0, "check failed: " + name)
        require(obj.is_file() and obj.stat().st_size > 0, "missing or empty object: " + name)
        if command[0] == "lean" and name != "ChunkCore":
            theorem = "allBlocks" if name == "Symbolic" else "packedRows_eq" if name == "Bridge" else "b" + name[5:]
            needle = "'OMA.E107CompactProof." + theorem + "' depends on axioms: "
            matches = [line for line in p.stdout.splitlines() if line.startswith(needle)]
            require(len(matches) == 1, "missing or ambiguous axiom result: " + name)
            values = {s.strip() for s in matches[0][len(needle):].strip("[]").split(",")}
            require(values and values <= {"propext", "Quot.sound", "Classical.choice"}, "unexpected axiom")
    row["object"] = fingerprint(obj)
    row["accepted"] = True
    persist()
require(len(result["checks"]) == 52 and all(row["accepted"] for row in result["checks"]), "incomplete replay")
result["component_accepted"] = True
persist()
print("Accepted Init-only projected equality of all 9538 packed clauses; no registered H2 acceptance.", flush=True)
