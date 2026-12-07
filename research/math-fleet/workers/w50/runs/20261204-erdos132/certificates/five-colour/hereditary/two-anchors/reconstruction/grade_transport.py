from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

source = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
work.mkdir(parents=True, exist_ok=True)
order = ["AnchorFrame","AnchorShape","FiveHueCodec","AnchoredDeck","AnchorStrictOrder","AnchorFields","AnchoredReconstruction","AnchorDeckClosure","AnchorLocalSeparation","AnchorSortedFace","PackedChartWitness","AnchorNumericLaws","AnchorCodecAppend","AnchorHereditaryExtension"]
hashes = {"AnchorFrame":"aaa621e43f1b3428d1cca4fcde665420a8c73529262da390b51c46b0578d99f9","AnchorShape":"329291f40169fdb3f9597a82e2607522069f79c8b5772805f532967cf87a647b","FiveHueCodec":"b352329302122ff5c0c3d70930e4015018710794def6729a6a0f558783195ba1","AnchoredDeck":"d8c9757f29855d18a0ff6d51c3f0a25a690df2076bc3567b8b1c03076879a28e","AnchorStrictOrder":"d4279202c2cfa6605bcaf10aaf896676c9879055cc6fe8a73e5f1961ed3de30b","AnchorFields":"945b474280410116cbe20927684c4de2c722f09d58518ce553659f5153928ab1","AnchoredReconstruction":"3a591fa8e4eee63a0f30121718366e237694c59d07da349d25ff97d3ce4ecbbc","AnchorDeckClosure":"923e64ed15887db4c20515cf2f9842a743f7f566af3a22f6190ebe67dfebcb5f","AnchorLocalSeparation":"465a799127e5a60fab813fa1c211177192d33ce6e47c2efd891d2e44b7d60eba","AnchorSortedFace":"d4845bb2588d9f485aef2913bae53137a0e479eae973882b16d8181b1b979ef3","PackedChartWitness":"b6ddb49e4da7714d38b888b26e3f7bfaa684fc6ae37dd9f31948bc7ee4759263","AnchorNumericLaws":"18d441fd631ffb9b43ddcb25fa1979ebb3428d0188e0653f3a4470144a9cff45","AnchorCodecAppend":"b192646eb9fde105258d246037400b56104e0fed3f1d55663a907d3a3214df44","AnchorHereditaryExtension":"84e6b8972c24543cb310c38cc20b7b356cc0e874d233800b38b0c6c98c5eac60"}
allowed = {"propext", "Classical.choice", "Quot.sound"}
failures = set()
env = dict(os.environ, LEAN_PATH=str(work), PYTHONUTF8="1")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
receipt = {"lean": version, "commit": os.getenv("GITHUB_SHA"), "steps": []}
for mod in order:
    path = source / (mod + ".lean")
    if not path.is_file():
        path = source.parent / path.name
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    assert digest == hashes[mod], (path, digest)
    src = data.decode("utf-8")
    imports = set(re.findall(r"^(?:public )?import ([\w.]+)", src, re.M))
    output_path = work / (mod + ".olean")
    command = ["lean", "-j1", "-o", str(output_path), path.name]
    target = work / path.name
    shutil.copyfile(path, target)
    result = {"module": mod, "source_sha256": digest, "command": command}
    failed_prerequisites = sorted(imports & failures)
    if failed_prerequisites:
        result["blocked_by"] = failed_prerequisites
        failures.add(mod)
    else:
        native = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, encoding="utf-8", errors="replace")
        print(mod, native.stdout, flush=True)
        result["stdout"] = native.stdout
        result["exit"] = native.returncode
        audit = {}
        for theorem in re.findall(r"^#print axioms ([\w.]+)", src, re.M):
            rows = [line for line in native.stdout.splitlines() if "'" + theorem + "'" in line]
            if len(rows) != 1:
                failures.add(mod)
                continue
            line = rows[0]
            if "does not depend on any axioms" in line:
                audit[theorem] = []
            elif "depends on axioms:" in line and "[" in line and "]" in line:
                names = set(re.findall(r"[\w.]+", line.split("[", 1)[1].split("]", 1)[0]))
                audit[theorem] = sorted(names)
                if not names <= allowed:
                    failures.add(mod)
            else:
                failures.add(mod)
        result["axioms"] = audit
        if native.returncode or not output_path.exists():
            failures.add(mod)
        else:
            result["object_sha256"] = hashlib.sha256(output_path.read_bytes()).hexdigest()
    receipt["steps"].append(result)
    (work / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
if failures:
    raise SystemExit("failed or blocked modules: " + ", ".join(sorted(failures)))
