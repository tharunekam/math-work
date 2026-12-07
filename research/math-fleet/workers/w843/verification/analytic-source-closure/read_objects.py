"""Read dependency metadata from the original accepted compiler objects."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import json
import subprocess
import time

area = Path(__file__).resolve().parent
workspace = area.parents[2]
archive = area.parent / "native-complete-47722743205/original.zip"
out = area / "object-analysis"
out.mkdir(exist_ok=True)
objects = out / "objects"
objects.mkdir(exist_ok=True)
expected_archive = "a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee"
assert sha256(archive.read_bytes()).hexdigest() == expected_archive
parts = []
with ZipFile(archive) as original:
    assert original.testzip() is None
    kernel = json.loads(original.read("kernel.json"))
    assert kernel["exit"] == 0 and len(kernel["modules"]) == 50
    for module in kernel["modules"]:
        name = module["name"].replace(".", "/") + ".olean"
        for suffix in ["", ".server", ".private"]:
            entry = "objects/" + name + suffix
            if entry not in original.namelist():
                continue
            data = original.read(entry)
            digest = sha256(data).hexdigest()
            if not suffix:
                assert digest == module["object_sha256"] and module["exit"] == 0
            destination = objects / (name + suffix)
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            parts.append({"entry": entry, "bytes": len(data), "sha256": digest})
lean = workspace / "toolchain/lean-4.33.1-linux/bin/lean"
version = subprocess.check_output([lean, "--version"], text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
command = [str(lean), "-j1", "-M768", "--run", str(area / "ReadObjects.lean")]
command += [str(objects / (module["name"].replace(".", "/") + ".olean"))
            for module in kernel["modules"]]
started = time.monotonic()
with (out / "stdout").open("wb") as log, (out / "stderr").open("wb") as err:
    run = subprocess.run(command, stdout=log, stderr=err, timeout=600)
rows = []
modules = []
for line in (out / "stdout").read_text().splitlines():
    if line.startswith("W843-OBJECT "):
        rows.append(json.loads(line.removeprefix("W843-OBJECT ")))
    elif line.startswith("W843-MODULE "):
        modules.append(json.loads(line.removeprefix("W843-MODULE ")))
receipt = {"exit": run.returncode, "lean": version.strip(), "command": command,
           "seconds": time.monotonic() - started, "original_archive_sha256": expected_archive,
           "reader_sha256": sha256((area / "ReadObjects.lean").read_bytes()).hexdigest(),
           "stdout_sha256": sha256((out / "stdout").read_bytes()).hexdigest(),
           "stderr_sha256": sha256((out / "stderr").read_bytes()).hexdigest(),
           "original_parts": parts, "modules": modules, "constants": len(rows),
           "scope": "Publication-planning metadata from previously accepted objects"}
(out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
(out / "declarations.json").write_text(json.dumps(rows, ensure_ascii=False) + "\n")
assert run.returncode == 0 and len(modules) == 50 and not (out / "stderr").read_bytes()
assert sum(row["constants"] for row in modules) == len(rows)
assert {"Fleet687.ClassicalGap.registered_gap", "Fleet687.ClassicalGap.registered_mass"} <= {
    row["name"] for row in rows}
print(json.dumps({"exit": run.returncode, "modules": len(modules), "constants": len(rows),
                  "seconds": receipt["seconds"]}))
