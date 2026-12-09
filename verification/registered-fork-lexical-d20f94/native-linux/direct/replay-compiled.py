"""Recheck the archived H1 declarations with the pinned Linux Lean kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("formal", type=Path, help="pinned Formal Conjectures checkout with its Mathlib cache")
parser.add_argument("fork", type=Path, help="the exact repaired submission fork checkout")
args = parser.parse_args()
formal = args.formal.resolve()
fork = args.fork.resolve()
receipt = json.loads((HERE / "compile-receipt.json").read_bytes())

def git_head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

assert git_head(formal) == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert git_head(formal / ".lake/packages/mathlib") == "0df444a360eaa60ab8c11dca51a86af692955474"
assert git_head(fork) == receipt["submission_fork"]
version = subprocess.check_output(["lean", "--version"], text=True)
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
source = (fork / receipt["source_path"]).read_bytes()
assert hashlib.sha256(source).hexdigest() == receipt["source_sha256"]
wrapper = source + receipt["appendix_text"].encode("utf-8")
assert hashlib.sha256(wrapper).hexdigest() == receipt["wrapper_sha256"]

parents = {
    "OMAStatements/S_oeis_a239207.olean": "98c16695a8535237da8fa2705b7c1bd4ba1c0faeb45a76f590ef87c6c8cac5e2",
    "OMAReductions/R_oeis_a239207_R1.olean": "aeeeed8936e37d86006f88e71d0f99a78a562907dcf0c0593face9e82c562631",
}
compressed = HERE / receipt["compressed_object"]["file"]
assert digest(compressed) == receipt["compressed_object"]["sha256"]
lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
with tempfile.TemporaryDirectory() as tmp:
    pool = Path(tmp)
    with zipfile.ZipFile(HERE.parent / "native-prerequisites.zip") as archive:
        for module, expected in parents.items():
            data = archive.read(".lake/build/lib/lean/" + module)
            assert hashlib.sha256(data).hexdigest() == expected
            target = pool / module
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    obj = pool / "OMASubmission_3.olean"
    with obj.open("wb") as stream:
        subprocess.run(["zstd", "-qd", "-c", str(compressed)], stdout=stream, check=True)
    assert digest(obj) == receipt["verdict"]["object"]["sha256"]
    env = dict(os.environ, LEAN_PATH=str(pool) + os.pathsep + lake_path, LEAN_NUM_THREADS="1")
    subprocess.run(["leanchecker", "-v", "OMASubmission_3"], cwd=formal, env=env, check=True)
