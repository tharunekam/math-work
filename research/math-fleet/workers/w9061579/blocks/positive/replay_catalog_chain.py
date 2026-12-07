#!/usr/bin/env python3
"""Check the catalog bridge from digest-bound inputs in a prepared FormalConjectures checkout.

Usage: python3 replay_catalog_chain.py FORMAL_CHECKOUT CATALOG_CHECKOUT POSITIVE_CHAINS_BUNDLE.json OUTPUT
Install the pinned Lean toolchain and run "lake exe cache get" in FORMAL_CHECKOUT first.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

FORMAL_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
CATALOG_REV = "997928d93fc1e23fe4f786e20b162f2d22330dcb"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
STATEMENT_SHA256 = "e2243da71d74f9d226d6259c76ccd6c236c9097fdce10708809a3e718b75855c"
HELPERS_SHA256 = "40cb519d8e7c1562b5ae04a5d4e1ee9f7d7a98be1bae5c2005f3dad57e10db2c"
BRIDGE_SHA256 = "5225e23f4fb6126d52c2d5b9cacc0d25c5c570f7d4f1f3c8bedaa3079c98e9a9"
STATEMENT = "OMAStatements/S_oeis_a087597.lean"
BRIDGE = "CatalogChain.lean"
HELPERS = ["BareConsecutive.lean", "NatGap.lean", "TableBridge.lean", "ChainGeometry.lean", "PositiveChain.lean"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def check(condition, message):
    if not condition:
        raise RuntimeError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read_bound(path, expected_hash):
    data = path.read_bytes()
    check(digest(data) == expected_hash, f"Unexpected SHA-256 for {path}")
    return data

def output(cmd, cwd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("formal", "catalog", "bundle", "output"):
        parser.add_argument(arg, type=lambda x: Path(x).resolve())
    args = parser.parse_args()
    check(output(["git","rev-parse","HEAD"], args.formal) == FORMAL_REV, "Unexpected FormalConjectures commit")
    check(output(["git","rev-parse","HEAD"], args.catalog) == CATALOG_REV, "Unexpected catalog commit")
    check(output(["lake","env","lean","--githash"], args.formal) == LEAN_REV, "Unexpected compiler commit")
    manifest = json.loads(read_bound(args.formal / "lake-manifest.json", MANIFEST_SHA256))
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    check(pins.get("mathlib") == MATHLIB_REV, "Unexpected mathlib manifest entry")
    for name, rev in pins.items():
        location = args.formal / ".lake/packages" / name
        check(output(["git","rev-parse","HEAD"], location) == rev, f"Unexpected package revision for {name}")
    env_output = output(["lake", "env", "printenv", "LEAN_PATH"], args.formal)
    lean_dirs = [str((args.formal / s).resolve()) for s in env_output.split(os.pathsep) if s]
    bundle = json.loads(read_bound(args.bundle, HELPERS_SHA256))
    check([m["filename"] for m in bundle["modules"]] == HELPERS, "Unexpected module graph")
    inputs = [(m["filename"], m["source"].encode("utf-8"), m["check_stdout"]) for m in bundle["modules"]]
    inputs.append((STATEMENT, read_bound(args.catalog / "statements/oeis-a087597.lean", STATEMENT_SHA256), None))
    inputs.append((BRIDGE, read_bound(Path(__file__).with_name(BRIDGE), BRIDGE_SHA256), None))
    report = dict(formal=FORMAL_REV, catalog=CATALOG_REV, lean=LEAN_REV, packages=pins, modules=[])
    args.output.mkdir(exist_ok=True, parents=True)
    receipt = args.output / "catalog-chain-receipt.json"

    # A clean scratch module root avoids accepting an .olean left over from a failed check.
    with tempfile.TemporaryDirectory() as workdir:
        root = Path(workdir).resolve()
        path = os.pathsep.join([str(root), *lean_dirs])
        for name, data, expected in inputs:
            src = root / name
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(data)
            olean = src.with_suffix(".olean")
            arguments = ["-j1"] + ([] if name == STATEMENT else ["-DwarningAsError=true"])
            arguments.extend(["-o", str(olean.relative_to(root)), name])
            shell = 'export LEAN_PATH="$1"; cd "$2" && shift 2 && exec lean "$@"'
            cmd = ["lake", "env", "bash", "-c", shell, "catalog-chain", path, str(root), *arguments]
            run = subprocess.run(cmd, cwd=args.formal, capture_output=True, text=True)
            accepted = run.returncode == 0 and olean.is_file()
            if expected is not None:
                accepted = accepted and run.stdout == expected and not run.stderr
            if name == BRIDGE:
                match = re.fullmatch(r"'A087597\.CatalogChain\.two_extensions' depends on axioms: \[([^\]]*)\]\n", run.stdout)
                accepted = accepted and not run.stderr and match is not None
                if match:
                    accepted = accepted and all(ax.strip() in AXIOMS for ax in match[1].split(","))
            item = dict(module=name, source_sha256=digest(data), exit=run.returncode, stdout=run.stdout,
                        stderr=run.stderr, accepted=accepted)
            if olean.is_file():
                item["olean_sha256"] = digest(olean.read_bytes())
            report["modules"].append(item)
            receipt.write_text(json.dumps(report, indent=2) + "\n")
            print(json.dumps(item), flush=True)
            check(accepted, f"Failed {name}; see {receipt}")

if __name__ == "__main__":
    main()
