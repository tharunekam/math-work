"""Read the exact transitive axiom ledger exported by stock Lean 4.33.1."""
import argparse
import ctypes
import os
import subprocess
import tempfile
from pathlib import Path

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("toolchain", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("theorem")
    args = parser.parse_args()
    source = Path(__file__).with_name("exported-axioms.c")
    with tempfile.TemporaryDirectory() as td:
        helper = Path(td) / "exported-axioms.so"
        subprocess.run(["cc", "-O2", "-shared", "-fPIC", "-I" + str(args.toolchain / "include"),
                        str(source), "-o", str(helper)], check=True)
        ctypes.CDLL(str(args.toolchain / "lib/lean/libleanshared.so"), mode=ctypes.RTLD_GLOBAL)
        query = ctypes.CDLL(str(helper)).w104_registered_axioms
        query.argtypes = (ctypes.c_char_p, ctypes.c_char_p)
        query.restype = ctypes.c_int
        return query(os.fsencode(args.module), args.theorem.encode())
if __name__ == "__main__":
    raise SystemExit(main())
