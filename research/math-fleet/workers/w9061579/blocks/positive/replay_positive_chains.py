#!/usr/bin/env python3
"""Replay the unrestricted positive-chain classification on stock Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--packet", type=Path, default=Path(__file__).with_name("POSITIVE_CHAINS_BUNDLE.json"))
    args = parser.parse_args()
    packet = json.loads(args.packet.read_text())
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    assert "4.33.1" in version, version
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(out), env.get("LEAN_PATH", "")])
        for module in packet["modules"]:
            source = module["source"].encode("utf8")
            assert hashlib.sha256(source).hexdigest() == module["source_sha256"]
            filename = module["filename"]
            (out / filename).write_bytes(source)
            olean = Path(filename).with_suffix(".olean").name
            cmd = [args.lean, "-j1", "-M520", "-DwarningAsError=true", "-o", olean, filename]
            done = subprocess.run(cmd, cwd=out, env=env, check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(done.stdout, end="", flush=True)
            assert "sorryAx" not in done.stdout
            if module.get("check_stdout"):
                assert done.stdout == module["check_stdout"], filename

if __name__ == "__main__":
    main()

