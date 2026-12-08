"""Load only SHA-checked native objects, then validate each physical right certificate with Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.stdout.reconfigure(encoding="utf-8")
directory = Path(__file__).resolve().parent
out = Path("right13-receipts").resolve()
out.mkdir(exist_ok=True)
compiler = Path(os.environ["E142_NATIVE"]).resolve()
version = subprocess.check_output([str(compiler), "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
allowed = {"propext", "Classical.choice", "Quot.sound"}
digest = lambda b: hashlib.sha256(b).hexdigest()

def restore(folder):
    root = Path(folder)
    assert root.is_dir(), root
    sources = list(root.rglob("*.olean"))
    assert sources, folder
    for obj in sources:
        record = obj.with_suffix(".json")
        raw = obj.read_bytes()
        history = json.loads(record.read_bytes())
        assert history["accepted"] and history["olean"] == digest(raw), obj
        stored = out / obj.name
        assert not stored.exists() or stored.read_bytes() == raw
        stored.write_bytes(raw)
        (out / record.name).write_bytes(record.read_bytes())

def compile_module(name, timeout, source_directory=directory):
    relative = (source_directory / (name + ".lean")).relative_to(Path.cwd()).as_posix()
    source = subprocess.check_output(["git", "cat-file", "blob", "HEAD:" + relative])
    checks = re.findall(r"^#print axioms ([\w.]+)$", source.decode(), re.M)
    assert checks
    (out / (name + ".lean")).write_bytes(source)
    command = [str(compiler), "-j1", "-M4096", "-o", name + ".olean", name + ".lean"]
    started = time.monotonic()
    log = out / (name + ".log")
    with log.open("wb") as stream:
        try:
            code = subprocess.run(command, cwd=out, env=dict(os.environ, LEAN_PATH=str(out)),
                                  stdout=stream, stderr=subprocess.STDOUT, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            code = 124
    raw = log.read_bytes()
    messages = raw.decode(errors="replace")
    axioms = {}
    for decl in checks:
        rule = "^'" + re.escape(decl) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        found = re.findall(rule, messages, re.M)
        if len(found) == 1:
            axioms[decl] = [x.strip() for x in found[0].split(",") if x.strip()]
    ok = code == 0 and set(axioms) == set(checks) and all(set(ds) <= allowed for ds in axioms.values())
    result = {"name": name, "accepted": ok, "version": version, "command": command, "exit": code,
              "seconds": round(time.monotonic() - started, 3), "input_sha256": digest(source),
              "stdout_sha256": digest(raw), "axioms": axioms}
    if ok:
        result["olean"] = digest((out / (name + ".olean")).read_bytes())
    else:
        print("RIGHT13_DIAGNOSTIC", name, messages[:11000], flush=True)
    (out / (name + ".json")).write_text(json.dumps(result, indent=2) + "\n")
    print("RIGHT13_VERDICT", json.dumps(result), flush=True)
    assert ok, name

mode = sys.argv[1]
if mode == "base":
    restore("left-base")
    assert digest((out / "DescendingOpen.olean").read_bytes()) == "88c2c7673a4edc2d9db9cc7bccfd5dc34e6df751389f4c038eaa8da1910b82e8"
    assert digest((out / "PackedRank13.olean").read_bytes()) == "75732e54bf290a95565d6cc326531d330fc98895e46126dcba5d23502840b155"
    compile_module("RightCommon", 500)
elif mode == "bank":
    restore("right-base")
    index = int(sys.argv[2])
    assert 0 <= index < 12
    compile_module("RightBank" + str(index), 3600)
elif mode == "complete":
    for location in ("right-base", "right-banks", "left-prefixes", "left-join"):
        restore(location)
    compile_module("CompleteRight13", 1800)
elif mode == "transport":
    restore("left-base")
    assert digest((out / "DescendingOpen.olean").read_bytes()) == "88c2c7673a4edc2d9db9cc7bccfd5dc34e6df751389f4c038eaa8da1910b82e8"
    compile_module("RightCommon", 500)
    target_dir = directory.parent / "right-row-transport"
    compile_module("RightTransfer", 600, target_dir)
    compile_module("RotatedExample", 1400, target_dir)
else:
    raise ValueError(mode)
