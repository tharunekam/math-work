"""Prepare and compile the exact registered E19 import chain."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

canonical = Path("canonical").resolve()
formal = Path("formal").resolve()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
entry = "OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1"
stager = canonical / "tools/oma_stage.lean"
assert hashlib.sha256(stager.read_bytes()).hexdigest() == "ccf2bd27bc87570ee91426abbac757757239c7a3087beacadca12d784c4610f4"
sources = json.loads((out / "registered-targets.json").read_bytes())
parents = json.loads((out / "prerequisites.json").read_bytes())
expected = parents | {path: row[0] for path, row in sources.items()}
configuration = formal / "lakefile.toml"
text = configuration.read_text(encoding="utf-8")
for library in ("OMAReductions", "OMAStatements"):
    (formal / library).mkdir(exist_ok=True)
    options = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
    globs = 'globs = ["' + library + '.+"]'
    if 'name = "' + library + '"' not in text:
        text += '\n[[lean_lib]]\nname = "' + library + '"\n' + globs + "\n" + options + "\n"
    elif globs + "\n" + options not in text:
        text = text.replace(globs + "\n", globs + "\n" + options + "\n", 1)
configuration.write_text(text, encoding="utf-8")
stage_command = ["timeout", "180", "lean", "--run", str(stager), str(canonical), entry, "--git"]
stage = subprocess.run(stage_command, cwd=formal, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
(out / "prebuild-stage.log").write_text(stage.stdout, encoding="utf-8")
print(stage.stdout, flush=True)
assert stage.returncode == 0, stage.returncode
identities = []
for path, expected_blob in expected.items():
    if not path.startswith(("reductions/", "statements/")):
        continue
    raw = (canonical / path).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == expected_blob, path
    library, prefix = ("OMAReductions", "R_") if path.startswith("reductions/") else ("OMAStatements", "S_")
    module = prefix + re.sub(r"[^A-Za-z0-9]", "_", Path(path).stem)
    generated = formal / library / (module + ".lean")
    assert generated.read_bytes() == raw, path
    identities.append({"path": path, "module": library + "." + module,
                       "git_blob": blob, "sha256": hashlib.sha256(raw).hexdigest()})
assert len(identities) == 7, identities
command = ["timeout", "7200", "lake", "build", entry]
receipt = {"started_at": datetime.now(timezone.utc).isoformat(), "command": command,
           "cwd": str(formal), "source_commit": "9b361c68cd0fe7c5f2ef1087c6a290a57b9c4bff",
           "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
           "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
           "lean": subprocess.check_output(["lean", "--version"], cwd=formal, text=True).strip(),
           "stage_command": stage_command, "stage_exit": stage.returncode, "staged_sources": identities}
(out / "prebuild.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
started = time.monotonic()
with (out / "prebuild.log").open("w", encoding="utf-8") as stream:
    process = subprocess.Popen(command, cwd=formal, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    for line in process.stdout:
        stream.write(line)
        stream.flush()
        print(line, end="", flush=True)
    code = process.wait()
receipt.update(exit=code, elapsed_seconds=time.monotonic() - started,
               completed_at=datetime.now(timezone.utc).isoformat())
(out / "prebuild.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print("E19_PREBUILD " + json.dumps(receipt, separators=(",", ":")), flush=True)
sys.exit(code)
