"""Reconstruct and exhaustively verify the archived horizon-15 finite Sidon witness."""
import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reserve(path, size):
    with path.open("w+b") as target:
        os.posix_fallocate(target.fileno(), 0, size)


def complete(path, contents):
    with path.open("r+b") as target:
        target.write(contents)
        target.truncate()


def run_checker(name, directory, argv, input_bytes=None):
    source = HERE / f"{name}.cpp"
    flags = ["g++", "-pipe", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]
    if hasattr(os, "memfd_create"):
        obj = os.memfd_create(f"{name}-object")
        exe = os.memfd_create(name)
        try:
            object_path, executable = (f"/proc/self/fd/{fd}" for fd in [obj, exe])
            subprocess.run([*flags, "-c", str(source), "-o", object_path], pass_fds=(obj,), check=True)
            subprocess.run(["g++", object_path, "-o", executable], pass_fds=(obj, exe), check=True)
            os.fchmod(exe, 0o700)
            return subprocess.check_output([executable, *argv], input=input_bytes, pass_fds=(exe,))
        finally:
            os.close(obj)
            os.close(exe)
    binary = directory / name
    subprocess.run([*flags, str(source), "-o", binary], check=True)
    return subprocess.check_output([binary, *argv], input=input_bytes)


def check(creation):
    params = HERE / "H15.params"
    pending_packet = HERE / f".H15-packet-{os.getpid()}"
    pending_receipt = HERE / f".H15-receipt-{os.getpid()}"
    if creation:
        reserve(pending_packet, 2 * creation.stat().st_size + 1024)
        reserve(pending_receipt, 8192)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        reconstructed = run_checker("replay", tmp, [params])
        a = list(map(int, reconstructed.split()))
        if len(a) != 32769 or a != sorted(set(a)) or a[0] < 0:
            raise ValueError("Incorrect length, ordering, or minimum")
        if creation and a != list(map(int, creation.read_text().split())):
            raise ValueError("Reconstruction differs from original search")
        if Path("/dev/stdin").exists():
            output = run_checker("verify", tmp, ["/dev/stdin"], reconstructed).decode()
        else:
            raw = tmp / "marks.txt"
            raw.write_bytes(reconstructed)
            output = run_checker("verify", tmp, [raw]).decode()
        stats = {k:int(v) for k,v in (line.split("=") for line in output.splitlines())}
        if stats["positive_differences"] != 536887296 or stats["sums_including_doubles"] != 536920065:
            raise ValueError("The exhaustive check did not cover every pair")
        ratio = max(Fraction(a[1 << k], (k + 1)*4**k) for k in range(16))
        packet = {"coefficient_numerator":ratio.numerator, "coefficient_denominator":ratio.denominator,
                  "horizon":15, "marks":a}
        encoded = (json.dumps(packet, separators=(",",":")) + "\n").encode()
        jsonfile = HERE / "H15.json"
        if creation:
            complete(pending_packet, encoded)
        elif jsonfile.read_bytes() != encoded:
            raise ValueError("Canonical witness bytes differ")
        dyadic = [{"level":k, "rank":1 << k, "mark":a[1 << k], "denominator":(k+1)*4**k,
                   "floor_cap":int(ratio * (k+1)*4**k)} for k in range(16)]
        evidence = {"horizon":15,"marks":len(a),"last_mark":a[-1],
                    "coefficient_numerator":ratio.numerator, "coefficient_denominator":ratio.denominator,
                    "attained_at":[k for k in range(16) if Fraction(a[1<<k],(k+1)*4**k)==ratio],
                    "exhaustive_verification":stats,"dyadic":dyadic,
                    "sha256":{f:digest(pending_packet if creation and f == "H15.json" else HERE/f)
                              for f in ["H15.json","H15.params","oracle.hpp","replay.cpp","verify.cpp"]}}
        receipt = json.dumps(evidence, indent=2) + "\n"
        target = HERE / "H15-checks.json"
        if creation:
            complete(pending_receipt, receipt.encode())
            pending_packet.replace(jsonfile)
            pending_receipt.replace(target)
        elif target.read_text() != receipt:
            raise ValueError("Receipt differs")
        print(f"H15 verified at coefficient {ratio}, final mark {a[-1]:,}, SHA-256 {digest(jsonfile)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-from", type=Path,
                        help="Write the canonical packet after confirming this separate list")
    try:
        check(parser.parse_args().write_from)
    finally:
        for kind in ["packet", "receipt"]:
            (HERE / f".H15-{kind}-{os.getpid()}").unlink(missing_ok=True)
