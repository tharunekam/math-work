"""Rebuild the finite proof preamble and its assembly from the adjacent submitted candidate."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
source = (root.parent / "Submission.lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == "38ed465c39483243a625f6dda2ede03417cf8b52a4993a886adda52e59fdfb30"
start = source.index(b"namespace W93Rup")
stop = source.index(b"def b0 := certify")
preamble = b"import Init\nset_option Elab.async false\n" + source[start:stop] + b"end W135S3Proof\n"
assert hashlib.sha256(preamble).hexdigest() == "7b0148e0c420614b47b6168ab125d89a218014f268c630a3563dfb10cde6c9a1"
lean = str(Path(sys.argv[1]).resolve())
with tempfile.TemporaryDirectory(dir=root) as temporary:
    work = Path(temporary)
    (work / "RiceData.lean").write_bytes(preamble)
    shutil.copyfile(root / "RiceAssembly.lean", work / "RiceAssembly.lean")
    env = dict(os.environ, LEAN_PATH=str(work))
    for name in ["RiceData", "RiceAssembly"]:
        subprocess.run([lean, "-j1", "-M", "850", "-o", name + ".olean", name + ".lean"],
                       cwd=work, env=env, check=True)
    subprocess.run([lean, "-j1", "--stdin"], input="import RiceAssembly\n#print axioms W135S3Proof.unsat\n",
                   cwd=work, env=env, text=True, check=True)
