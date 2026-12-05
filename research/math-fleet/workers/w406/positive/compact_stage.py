"""Compile the original W406 numeric modules with Lean Init as the sort's sole import.

The original three .lean files are generated at the W406 source revision specified
in kernel_inventory.py's hash ledger. No definition or theorem is modified.
"""
import argparse
import os
from pathlib import Path
import subprocess

from kernel_inventory import COMPACT_PROOF_SORT, COMPILER, MINIMAL_MODULES, MODULES, digest, write_json

MINIMAL_HEADERS = {
    "ProofSort": "prelude\nimport Init.Data.List.Perm",
    "PositiveNat": "prelude\nimport Init.Data.Nat.Log2\nimport Init.Data.List.Nat\nimport MathFleet.W406.ProofSort",
    "CatalogueCore": "prelude\nimport Init.Data.Array.Basic\nimport Init.Data.Nat.Gcd\nimport MathFleet.W406.PositiveNat"
}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path, help="root containing the staged MathFleet/W406 sources")
    p.add_argument("output", type=Path)
    p.add_argument("--minimal-imports", action="store_true", help="Limit all three modules to the required Init imports")
    args = p.parse_args()
    original, output = args.original.resolve(), args.output.resolve()
    if original == output:
        p.error("the separate output path preserves the verified original")
    compiler = subprocess.check_output(["lean","--version"], text=True).strip()
    if COMPILER not in compiler or "version 4.33.1," not in compiler:
        raise ValueError("wrong Lean toolchain")
    steps = []
    for name, sha in MODULES.items():
        rel = Path("MathFleet/W406") / (name+".lean")
        data = (original/rel).read_bytes()
        if digest(data) != sha:
            raise ValueError(f"wrong {name} source")
        if args.minimal_imports:
            data = MINIMAL_HEADERS[name].encode() + b"\n" + data.partition(b"\n")[2]
            if digest(data) != MINIMAL_MODULES[name]:
                raise ValueError(f"unrecognized minimal {name} module")
        elif name == "ProofSort":
            old = b"import Std\n"
            if not data.startswith(old) or data.count(old) != 1:
                raise ValueError("ambiguous ProofSort module import")
            data = b"import Init\n" + data[len(old):]
            if digest(data) != COMPACT_PROOF_SORT:
                raise ValueError("unexpected compact sort source")
        src = output / rel
        src.parent.mkdir(exist_ok=True, parents=True)
        src.write_bytes(data)
        log = src.with_suffix(".log")
        cmd = ["lean", "-j1", "-M", "700", "-DwarningAsError=true", "-o", str(src.with_suffix(".olean")), str(src)]
        with log.open("w") as f:
            result = subprocess.run(cmd, cwd=output, env={**os.environ,"LEAN_PATH":str(output)},
                                    stdout=f, stderr=subprocess.STDOUT, check=False)
        steps.append({"module":name,"command":cmd,"original_source_sha256":sha,"source_sha256":digest(data),
                      "exit_status":result.returncode,"stdout_sha256":digest(log.read_bytes())})
        write_json(output/"compact-build.json",{"compiler":compiler,"steps":steps})
        if result.returncode or log.read_bytes().strip():
            raise SystemExit(f"module {name} failed; see {log}")
if __name__ == "__main__":
    main()
