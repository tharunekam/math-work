"""Check endpoint reversal and the two historical original-theorem instances in the real Lean kernel."""
import hashlib
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import zipfile


repo, engine = (Path(a).resolve() for a in sys.argv[1:3])
engine.mkdir(parents=True, exist_ok=True)
worker = repo / "research/math-fleet/workers/w117"
root = worker / "ap-only-eight"
reduction = root / "spectrum/reductions"
original = worker / "chunk-verification/verified/linked-eight/original"


def checked_zip(path, expected):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected, str(path)
    return zipfile.ZipFile(io.BytesIO(raw))


with checked_zip(original / "eight.zip", "c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755") as archive:
    for module in ["KernelBridge", "OriginalBridge"]:
        (engine / (module + ".olean")).write_bytes(archive.read("formal/" + module + ".olean"))
    packed = io.BytesIO(archive.read("evidence/link-evidence/linked-cut-objects.tar.xz"))
    with tarfile.open(fileobj=packed, mode="r:xz") as inner:
        (engine / "PureCut.olean").write_bytes(inner.extractfile("PureCut.olean").read())
with checked_zip(original / "signed.zip", "782a1589756b39f84fa651c63e19d1b29a3ac86974e59ffec22c59eae4ceab1d") as archive:
    (engine / "SignedOfCut.olean").write_bytes(archive.read("SignedOfCut.olean"))
with checked_zip(reduction / "lean/verified45/original-45.zip", "fa4ead47dfc31820624d0e77d769d899a40727528217142945c84cd8552b7dea") as archive:
    for module in ["SignedOriginal", "SignedReplay"]:
        (engine / (module + ".olean")).write_bytes(archive.read("formal/" + module + ".olean"))
with checked_zip(reduction / "edge-order/positive-167/kernel/EightRed/part0/kernel.zip", "cb76411873624d6f1a90bf6af71584d96b90bdf2259381222a101842ca7b5c87") as archive:
    for name in archive.namelist():
        if name.endswith(".olean"):
            (engine / Path(name).name).write_bytes(archive.read(name))

env = os.environ.copy()
env["LEAN_PATH"] = str(engine) + os.pathsep + env.get("LEAN_PATH", "")
env["GITHUB_SHA"] = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
failed = []
for path in [reduction / "boundary-reflection/EndpointReflection.lean",
             reduction / "lean/ordinary-union/EightHistorical.lean"]:
    shutil.copy(path, engine / path.name)
    result = subprocess.run([sys.executable, str(root / "compile_module.py"), path.stem], cwd=engine, env=env)
    if result.returncode:
        failed.append(path.stem)
if "EndpointReflection" not in failed:
    combined = engine / "EndpointReflectionIff.lean"
    base = (reduction / "boundary-reflection/EndpointReflection.lean").read_bytes()
    append = (reduction / "boundary-reflection/iff-completion/EndpointReflectionAppend.lean.inc").read_bytes()
    combined.write_bytes(base + b"\n" + append)
    result = subprocess.run([sys.executable, str(root / "compile_module.py"), combined.stem], cwd=engine, env=env)
    if result.returncode:
        failed.append(combined.stem)
if failed:
    raise SystemExit("Lean rejected " + ", ".join(failed))
