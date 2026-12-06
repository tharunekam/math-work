"""Verify the accepted original Linux objects and recompile each corrected final certificate."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

here = Path(__file__).resolve().parent
spec = json.loads((here / "inputs.json").read_bytes())
rows = json.loads((here.parents[1] / "witness-rows/manifest.json").read_bytes())
result = Path("witness-verification").resolve()
result.mkdir(exist_ok=True)
lean = Path(sys.argv[1]).resolve()
version = subprocess.check_output([str(lean), "--version"], text=True).strip()
assert spec["kernel"] in version
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
report = {"worker": os.environ["GITHUB_SHA"], "lean": version, "release_sha256": spec["compiler_sha256"],
          "lean_executable_sha256": sha256(lean.read_bytes()).hexdigest(), "cases": {}, "complete": False}
def digest(raw):
    return sha256(raw).hexdigest()
def save():
    (result / "kernel.json").write_text(json.dumps(report, indent=2) + "\n")
def gh_api(path):
    return subprocess.check_output(["curl", "-fsSL", "--retry", "2", "--max-time", "120",
        "-H", "Authorization: Bearer " + os.environ["GH_TOKEN"],
        "https://api.github.com/repos/tharunekam/math-work/" + path])
def axioms(data):
    answer = {}
    for line in data.decode().splitlines():
        m = pattern.fullmatch(line)
        if m:
            name = m.group(1)
            vals = sorted(k.strip() for k in (m.group(2) or "").split(",") if k.strip())
            assert name not in answer and set(vals) <= allowed
            answer[name] = vals
    return answer

for key, record in spec["cases"].items():
    gap = int(key)
    final = "Case" + key + "Witness"
    current = rows["cases"][key]["modules"]
    area = result / final
    area.mkdir()
    meta = json.loads(gh_api("actions/artifacts/" + str(record["artifact"])))
    assert meta["workflow_run"]["id"] == spec["run"] and meta["workflow_run"]["head_sha"] == spec["head"]
    assert meta["digest"] == record["digest"] and meta["size_in_bytes"] == record["bytes"]
    raw = gh_api("actions/artifacts/" + str(record["artifact"]) + "/zip")
    assert len(raw) == record["bytes"] and "sha256:" + digest(raw) == record["digest"]
    item = {"artifact": record["artifact"], "digest": record["digest"], "reused_modules": {}, "complete": False}
    report["cases"][key] = item
    with tempfile.TemporaryDirectory() as tmp, ZipFile(BytesIO(raw)) as zipfile:
        build = Path(tmp)
        assert zipfile.testzip() is None
        original = json.loads(zipfile.read("kernel.json"))
        assert original["worker"] == spec["head"] and original["gap"] == gap and original["kernel"] == version
        assert original["complete"] is False and original["modules"][final]["accepted"] is False
        needed = {"Component": rows["core"], "WitnessRows": rows["logic"]}
        needed.update({name: value["sha256"] for name, value in current.items() if name != final})
        assert set(original["modules"]) == set(needed) | {final}
        for name, pin in needed.items():
            old = original["modules"][name]
            assert old["exit"] == 0 and old["accepted"] is True
            source = zipfile.read("sources/" + name + ".lean")
            output = zipfile.read(name + ".log")
            assert digest(source) == old["source_sha256"] == pin
            assert digest(output) == old["stdout_sha256"]
            assert b"warning:" not in output and b"sorryAx" not in output
            printed = axioms(output)
            assert len(printed) == len(re.findall(rb"^#print\s+axioms\s+", source, re.M))
            if name in current:
                assert set(printed) == set(current[name]["reports"])
            prefix = "sources/" + name + ".olean"
            members = [fn for fn in zipfile.namelist() if fn == prefix or fn.startswith(prefix + ".")]
            assert prefix in members
            saved = {}
            for entry in members:
                body = zipfile.read(entry)
                filename = entry.removeprefix("sources/")
                assert filename == Path(filename).name
                saved[filename] = digest(body)
                (build / filename).write_bytes(body)
            assert saved[name + ".olean"] == old["object_sha256"]
            item["reused_modules"][name] = {"source_sha256": pin, "objects": saved, "axioms": printed}
        old_final = zipfile.read("sources/" + final + ".lean")
        source = (here / (final + ".lean")).read_bytes()
        assert digest(source) == record["final"] == current[final]["sha256"]
        old_lines, new_lines = old_final.splitlines(), source.splitlines()
        assert len(old_lines) == len(new_lines)
        diff = [(a, b) for a, b in zip(old_lines, new_lines) if a != b]
        assert len(diff) == 1 and all(line.startswith(b"  have evidence : Sound witnessPoints modulusRows :=") for line in diff[0])
        (build / (final + ".lean")).write_bytes(source)
        shutil.copyfile(build / (final + ".lean"), area / (final + ".lean"))
        command = [str(lean), "-DwarningAsError=true", "-o", final + ".olean", final + ".lean"]
        started = time.monotonic()
        checked = subprocess.run(command, cwd=build, env=dict(os.environ, LEAN_PATH=str(build)),
                                 capture_output=True, timeout=180)
        out = checked.stdout + checked.stderr
        (area / "stdout.log").write_bytes(out)
        decls = axioms(out)
        item.update(command=command, exit=checked.returncode, seconds=round(time.monotonic()-started, 3),
                    source_sha256=digest(source),stdout_sha256=digest(out),axioms=decls)
        save()
        print(final, item["seconds"], out.decode(), flush=True)
        assert checked.returncode == 0 and not checked.stderr and b"warning:" not in out
        assert set(decls) == set(current[final]["reports"]) and (build / (final + ".olean")).is_file()
        for path in build.glob(final + ".olean*"):
            shutil.copyfile(path, area / path.name)
        item.update(complete=True, object_sha256=digest((area / (final + ".olean")).read_bytes()))
        save()
report["complete"] = len(report["cases"]) == 2 and all(c["complete"] for c in report["cases"].values())
save()
assert report["complete"]
