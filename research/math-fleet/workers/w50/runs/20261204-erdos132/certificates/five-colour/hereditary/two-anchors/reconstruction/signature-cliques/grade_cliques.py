from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
work.mkdir(exist_ok=True, parents=True)
manifest = json.loads((root / "kernel-sources.json").read_text(encoding="utf8"))
subprocess.run(["node", str(root / "generate_clique_modules.mjs"), str(work)], check=True)
env = dict(os.environ, LEAN_PATH=str(work), PYTHONUTF8="1")
compiler = subprocess.check_output(["lean", "--version"], text=True).strip()
assert manifest["compiler"] in compiler
certificates = {"lean": compiler, "commit": os.getenv("GITHUB_SHA"), "modules": []}
for module, required in manifest["modules"].items():
    filename = work / (module + ".lean")
    data = filename.read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    assert actual == required
    command = ["lean", "-j1", "-o", module + ".olean", filename.name]
    p = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf8", errors="replace", text=True)
    print(module, p.stdout, flush=True)
    item = {"module": module, "source_sha256": actual, "command": command,
            "exit": p.returncode, "stdout": p.stdout}
    certificates["modules"].append(item)
    out = work / (module + ".olean")
    if out.exists():
        item["object_sha256"] = hashlib.sha256(out.read_bytes()).hexdigest()
    (work / "kernel.json").write_text(json.dumps(certificates, indent=2)+"\n", encoding="utf8")
    p.check_returncode()
    assert out.exists()
    for term in re.findall(r"^#print axioms ([\w.]+)", data.decode("utf8"), re.M):
        lines = [s for s in p.stdout.splitlines() if "'" + term + "'" in s]
        assert len(lines) == 1, (module, term)
        if "does not depend on any axioms" in lines[0]:
            continue
        assert "depends on axioms: [" in lines[0], lines[0]
        attrs = set(re.findall(r"[\w.]+", lines[0].split("[",1)[1].split("]",1)[0]))
        assert attrs <= {"propext","Classical.choice","Quot.sound"}, (term,attrs)
