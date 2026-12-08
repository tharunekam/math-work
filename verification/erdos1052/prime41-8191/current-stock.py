"""Check the forced-8191 proof with the existing stock driver at the audited revision."""
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys


def main():
    root = Path.cwd()
    base = "1ec8bdb716e94de3250b015354b86fe1049e0102"
    if os.name == "nt":
        shell = 'export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8; exec /usr/bin/python3 -I "$@"'
        script = Path(__file__).resolve().relative_to(root).as_posix()
        return subprocess.call([r"C:\msys64\usr\bin\bash.exe", "--noprofile", "--norc", "-c",
                                shell, "forced-8191", script, *sys.argv[1:]])
    path = root / "harness/verification/erdos1052/four-registered-stock/run.py"
    expected = "60ddfbdb06919e9cae8597f05cdc9d6ca4fc0d369b2df9d1a9aa7f1b6141122b"
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError("shared driver digest differs from the audited bytes")
    spec = importlib.util.spec_from_file_location("stock_driver", path)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    target, _, _, _, parent = driver.CASES["h1"]
    driver.CASES = {"h1": (target, "research/erdos1052/prime41-8191/repaired-input",
                           "f59730e31d5fc80704af93ec3f6da6da4e7a0e44",
                           "051af7a9e1d0bf1e3877fd8060103ad16918b3acec00e2d11daaba052409827b",
                           parent)}
    driver.BASE = base
    return driver.main()


if __name__ == "__main__":
    sys.exit(main())
