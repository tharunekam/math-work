"""Compile the bit checker and bind its complete output to a canonical witness JSON."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "verify_bits.cpp"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def result(packet_path):
    raw = packet_path.read_bytes()
    packet = json.loads(raw)
    marks = packet["marks"]
    horizon = packet["horizon"]
    if len(marks) != (1 << horizon) + 1:
        raise ValueError("Incorrect horizon length")
    numeric_input = ("\n".join(map(str, marks)) + "\n").encode()
    flags = ["g++", "-pipe", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror"]
    if hasattr(os, "memfd_create"):
        # Anonymous files keep compiler objects and executables off the work disk.
        obj = os.memfd_create("sidon-check-object")
        exe = os.memfd_create("sidon-check")
        try:
            object_path, executable = (f"/proc/self/fd/{fd}" for fd in [obj, exe])
            subprocess.run([*flags, "-c", str(SOURCE), "-o", object_path],
                           pass_fds=(obj,), check=True)
            subprocess.run(["g++", object_path, "-o", executable],
                           pass_fds=(obj, exe), check=True)
            os.fchmod(exe, 0o700)
            run = subprocess.run([executable], input=numeric_input, capture_output=True,
                                 pass_fds=(exe,), check=True)
        finally:
            os.close(obj)
            os.close(exe)
    else:
        with tempfile.TemporaryDirectory() as folder:
            binary = Path(folder) / "verify_bits"
            subprocess.run([*flags, str(SOURCE), "-o", str(binary)], check=True)
            run = subprocess.run([binary], input=numeric_input, capture_output=True, check=True)
    return {"horizon": horizon, "marks": len(marks), "modulus": 1024,
            "canonical_witness_sha256": digest(raw),
            "verifier_source_sha256": digest(SOURCE.read_bytes()),
            "stdin_sha256": digest(numeric_input), "exit_code": run.returncode,
            "stdout": run.stdout.decode(), "stderr": run.stderr.decode()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    serialized = json.dumps(result(args.packet), indent=2) + "\n"
    if args.compare and args.compare.read_text() != serialized:
        raise ValueError("Computed bit-check receipt differs from the supplied receipt")
    print(serialized, end="")
