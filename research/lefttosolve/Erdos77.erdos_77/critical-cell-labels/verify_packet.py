"""Verify the archived kernel results and optionally rerun the identical 35 sources."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
ARCHIVE_SHA = "545e32cddaf4249bdb20a7cbb7873f8e4109c96b25e964aa03dc8295b00ef826"
SOURCE_REV = "554b1b04ba640ce80a68233abc9b0784d1269fa3"
DONOR_REV = "12a1781f83ae71745f9bf2ca67afb717125508e5"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(published, stage):
    archive = ROOT / "native-cell-47681964316.zip"
    require(sha256(archive.read_bytes()).hexdigest() == ARCHIVE_SHA, "archive checksum")
    with ZipFile(archive) as bundle:
        receipt = json.loads(bundle.read("receipt.json"))
        hashes = json.loads(bundle.read("source-sha256.json"))
        port = json.loads(bundle.read("external-lean4331-port.json"))
        invocation = json.loads(bundle.read("invocation.json"))
        require(receipt["source_commit"] == SOURCE_REV, "unrecognized verification revision")
        require(invocation["formal_conjectures_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53", "formal pin")
        require(invocation["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474", "mathlib pin")
        require("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean_version"], "Lean pin")
        require(set(hashes) == set(receipt["modules"]) and len(hashes) == 35, "module coverage")
        require(port["revision"] == DONOR_REV, "published source revision")
        total = 0
        for name, record in receipt["modules"].items():
            if name == "ErdosFirstMomentExternal":
                data = subprocess.check_output(["git", "-C", str(published), "show",
                                                DONOR_REV + ":ProbMethodCombinatorics/Ramsey.lean"])
                require(sha256(data).hexdigest() == port["original_sha256"], "published source hash")
                old = b"theorem exists_coloring_no_isMonochromatic (n k : \xe2\x84\x95) (hk : 2 \xe2\x89\xa4 k)"
                require(data.count(old) == 1, "published binder anchor")
                data = data.replace(old, old.replace(b"(hk :", b"(_hk :"))
            else:
                data = (ROOT / "lean" / (name + ".lean")).read_bytes()
            digest = sha256(data).hexdigest()
            require(digest == hashes[name] == record["source_sha256"], name + " source hash")
            (stage / (name + ".lean")).write_bytes(data)
            require(record["accepted"] and record["exit_code"] == 0 and not record["diagnostics"], name + " verification")
            require(sha256(bundle.read("logs/" + name + ".log")).hexdigest() == record["log_sha256"], name + " log")
            audits = record["axioms"]
            requested = re.findall(rb"(?m)^#print axioms ([\w.]+)\s*$", data)
            require({s.decode() for s in requested} == set(audits), name + " declarations")
            require(all(set(values) <= ALLOWED for values in audits.values()), name + " axioms")
            total += len(audits)
        require(total == 108, "audit count")
        print(f"Matched {len(hashes)} exact Lean inputs, {total} native axiom audits, and every original compiler log.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--published", type=Path, required=True, help="pinned yidiq7/ProbMethodCombinatorics checkout")
    parser.add_argument("--lean", help="path to Lean 4.33.1 for a fresh compiler replay")
    parser.add_argument("--output", type=Path, help="directory for fresh compiler objects and receipts")
    parser.add_argument("--core-overlay", default="", help="the LEAN_PATH from the pinned Formal Conjectures lake env")
    args = parser.parse_args()
    if args.lean and not args.output:
        parser.error("--lean requires --output")
    with TemporaryDirectory() as temp:
        stage = Path(temp)
        verify(args.published.resolve(), stage)
        if args.lean:
            subprocess.run([sys.executable, str(ROOT / "check_cell_grid.py"), "--lean", args.lean,
                            "--commit", SOURCE_REV, "--source", str(stage), "--output", str(args.output.resolve()),
                            "--core-overlay", args.core_overlay], check=True)


if __name__ == "__main__":
    main()
