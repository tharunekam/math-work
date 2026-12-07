"""Reconstruct and check the exact 7,799-site proof with the registered release."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    receipt = json.loads((here / "Numerical300-native.json").read_bytes())
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise RuntimeError("This replay requires the registered Lean 4.33.1 revision")
    core = (here / "CoverBlock.lean").read_bytes()
    module = (here / "Numerical300.lean").read_bytes()
    prefix = b"import CoverBlock\n"
    assert module.startswith(prefix)
    assert sha256(module).hexdigest() == receipt["numeric_module_sha256"]
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        source = directory / "Numerical300Standalone.lean"
        source.write_bytes(core + b"\n" + module[len(prefix):])
        assert sha256(source.read_bytes()).hexdigest() == receipt["source_sha256"]
        cmd = [args.lean, "-j1", "-M420", "-DElab.async=false", "-DwarningAsError=true", "--json", source.name]
        replay = subprocess.run(cmd, cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(replay.stdout.decode(), end="")
    if replay.returncode:
        raise SystemExit(replay.returncode)
    if sha256(replay.stdout).hexdigest() != receipt["stdout_sha256"]:
        raise RuntimeError("Native audit output differs from the pinned replay")
    print("The complete source and all three audits match the registered Linux replay.")

if __name__ == "__main__":
    main()
