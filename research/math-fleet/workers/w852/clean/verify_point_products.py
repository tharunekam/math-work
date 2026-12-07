"""Compile the exact three-source PR and independently replay the resulting kernel objects."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

modules = {
    "FiberwiseLex": {
        "sha256": "dd11437e708710590d65b2496c6967438e1d94b59ec6b71d9e9696293a29ff1c",
        "audits": [
            "OrdinalRay.fiberwise_lex_embedding"
        ]
    },
    "ConstantOrderCopy": {
        "sha256": "c0c5417f408d797c8184e8ebe5620c06721d4ce6a7cfba0d30d054ca13bd906b",
        "audits": [
            "OrdinalRay.constant_order_copy_prod"
        ]
    },
    "HomogeneousOrdinalProducts": {
        "sha256": "74b8bad6d3b8ff15cce5d8acf7274a75d70c216ebb1ca19ec61ef445c093e6e6",
        "audits": [
            "OrdinalRay.homogeneous_order_copies_iff",
            "OrdinalRay.homogeneous_order_copies_prod",
            "OrdinalRay.homogeneous_initial_ordinal",
            "OrdinalRay.homogeneous_order_copies_transport",
            "OrdinalRay.homogeneous_ordinal_mul"
        ]
    }
}
root = Path.cwd()
stage = root / "stage"
log = root / "result"
formal = root / "formal"
exe = Path((log / "lean-exe.txt").read_text().strip())
env = dict(os.environ)
env["PATH"] = str(exe.parent) + os.pathsep + env["PATH"]
paths = (log / "lean-path.txt").read_text().strip().split(os.pathsep)
env["LEAN_PATH"] = os.pathsep.join([str(stage), *(str((formal / x).resolve()) for x in paths)])
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rows = []
for name, spec in modules.items():
    src, obj = stage / (name + ".lean"), stage / (name + ".olean")
    assert digest(src) == spec["sha256"]
    cmd = [str(exe), "-j1", "-DElab.async=false", "-DwarningAsError=true", "--root=" + str(stage), "-o", obj.name, src.name]
    proc = subprocess.run(cmd, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    data = proc.stdout.decode()
    print(data, flush=True)
    (log / (name + ".log")).write_bytes(proc.stdout)
    row = {"module": name, "source_commit": env["SOURCE"], "source_sha256": digest(src), "command": cmd, "exit": proc.returncode, "stdout": data, "audits": {}}
    rows.append(row)
    def save():
        (log / "point-products.json").write_text(json.dumps(rows, indent=2) + "\n")
    save()
    assert proc.returncode == 0 and obj.read_bytes()[:5] == b"olean"
    assert not re.search(r": (?:error|warning):", data)
    for decl in spec["audits"]:
        m = re.search("'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", data)
        if m:
            axioms = [a.strip() for a in m[1].split(",") if a.strip()]
        else:
            assert "'" + decl + "' does not depend on any axioms" in data, decl
            axioms = []
        assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
        row["audits"][decl] = axioms
    row["object_sha256"] = digest(obj)
    check = [str(exe.with_name("leanchecker" + exe.suffix)), "-v", name]
    replay = subprocess.run(check, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    row.update(replay_command=check, replay_exit=replay.returncode)
    (log / (name + ".kernel.log")).write_bytes(replay.stdout)
    row["replay_log_sha256"] = hashlib.sha256(replay.stdout).hexdigest()
    save()
    print(replay.stdout.decode()[-1000:], flush=True)
    assert replay.returncode == 0
    shutil.copy2(src, log)
    shutil.copy2(obj, log)
