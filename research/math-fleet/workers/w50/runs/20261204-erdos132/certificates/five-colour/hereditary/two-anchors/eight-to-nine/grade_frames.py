from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

source = Path(__file__).resolve().parent
build = Path(sys.argv[1]).resolve()
family = sys.argv[2]
build.mkdir(exist_ok=True, parents=True)
manifest = json.loads((source / "frame-kernel.json").read_text(encoding="utf8"))
env = dict(os.environ, LEAN_PATH=str(build))
version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
if manifest["leanCommit"] not in version and manifest["leanCommit"][:12] not in version:
    raise ValueError(version)
subprocess.run(["node", str(source / "emit_frame_kernel.mjs"), str(build)], check=True)
names = ["FramedDeck"] + manifest["families"][family]["order"]
if family == "FrameD":
    names.append("AnchorRarity")
audit = {"source": os.environ["GITHUB_SHA"], "family": family, "version": version, "modules": []}
def save():
    (build / "receipt.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf8")
for name in names:
    path = build / (name + ".lean")
    if not path.exists():
        path.write_bytes((source / (name + ".lean")).read_bytes())
    body = path.read_bytes()
    digest = hashlib.sha256(body).hexdigest()
    if digest != manifest["modules"][name]:
        raise ValueError("source SHA256 differs: " + name)
    command = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
    check = subprocess.run(command, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = check.stdout.decode("utf8", errors="strict")
    print(name, log, flush=True)
    entry = {"name": name, "sha256": digest, "command": command, "exit": check.returncode, "output": log}
    audit["modules"].append(entry)
    save()
    if check.returncode:
        raise SystemExit(check.returncode)
    if "warning:" in log or "error:" in log:
        raise ValueError("diagnostics: " + name)
    for line in log.splitlines():
        if "depends on axioms:" not in line:
            continue
        match = re.search(r"\[([^\]]*)\]", line)
        if not match or not set(x.strip() for x in match[1].split(",")).issubset({"propext","Classical.choice","Quot.sound"}):
            raise ValueError("unapproved axiom: " + line)
    expected = body.decode("utf8").count("#print axioms ")
    observed = sum("depends on axioms:" in l or "does not depend on any axioms" in l for l in log.splitlines())
    if expected != observed:
        raise ValueError(f"incomplete audit for {name}: {expected} vs {observed}")
audit["complete"] = True
save()
