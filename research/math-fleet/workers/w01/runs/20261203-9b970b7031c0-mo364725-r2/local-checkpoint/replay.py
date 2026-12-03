"""Read-only replay of the frozen draft; compiled files live in a private tempdir."""

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


SOURCE_SHA256 = "f04d09ab6fce885f36121911e92c78148aa7b074cbe660397aef5e276dae8258"
STATEMENT_BLOB = "94f33fe0d27ee2528a59907c08ccc93217e8ae62"
LEAN_OPTIONS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["focused", "original-import"])
    args = parser.parse_args()
    inputs = Path(__file__).resolve().parent
    source = (inputs / "Draft.lean").read_bytes()
    statement = (inputs / "canonical-statement.lean").read_bytes()
    assert hashlib.sha256(source).hexdigest() == SOURCE_SHA256
    assert hashlib.sha1(
        f"blob {len(statement)}\0".encode() + statement
    ).hexdigest() == STATEMENT_BLOB
    assert statement.startswith(b"import Mathlib\n")

    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        (stage / "OMAStatements").mkdir()
        if args.mode == "focused":
            imports = (inputs / "focused-imports.txt").read_bytes()
            statement = imports + statement.removeprefix(b"import Mathlib\n")
        (stage / "OMAStatements/S_mo_364725.lean").write_bytes(statement)
        (stage / "Candidate.lean").write_bytes(source)
        shutil.copyfile(inputs / "Audit.lean", stage / "Audit.lean")
        env = dict(os.environ, LEAN_PATH=tmp + ":" + os.environ["LEAN_PATH"])
        for name in ["OMAStatements/S_mo_364725", "Candidate"]:
            print("Compiling", name, flush=True)
            subprocess.run(
                ["lean", *LEAN_OPTIONS, "-o", name + ".olean", name + ".lean"],
                cwd=stage, env=env, check=True,
            )
        result = subprocess.run(
            ["lean", *LEAN_OPTIONS, "Audit.lean"], cwd=stage, env=env, check=True,
            stdout=subprocess.PIPE, text=True,
        )
        print(result.stdout, end="")
        expected = ("'OMA.R_mo_364725_R2.main' depends on axioms: "
                    "[propext, Classical.choice, Quot.sound]")
        if expected not in result.stdout.splitlines():
            raise RuntimeError("Unexpected axiom audit")


if __name__ == "__main__":
    main()
