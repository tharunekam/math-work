"""Compile DirectReturnBounds and replay its four Lean theorems with the pinned kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
NAMES = ["level18", "level24", "endpoint18", "endpoint24"]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--bin", type=Path, required=True, help="Lean 4.33.1 release bin directory")
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    binary = args.bin.resolve()
    commands = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        source = work / "DirectReturnBounds.lean"
        shutil.copyfile(args.source, source)
        env = {**os.environ, "PATH": str(binary) + os.pathsep + os.environ["PATH"],
               "LEAN_PATH": str(work)}

        def run(argv):
            proc = subprocess.run(argv, cwd=work, env=env, capture_output=True, text=True)
            commands.append({"argv": argv, "exit_code": proc.returncode,
                             "stdout": proc.stdout, "stderr": proc.stderr})
            if proc.returncode:
                raise RuntimeError(f"{argv} exited {proc.returncode}\n{proc.stdout}{proc.stderr}")
            return proc.stdout

        version = run(["lean", "--version"])
        if "version 4.33.1" not in version or PIN not in version:
            raise RuntimeError("unexpected Lean toolchain: " + version)
        flags = ["-j1", "-M650", "-DElab.async=false", "-DwarningAsError=true"]
        run(["lean", *flags, "-o", "DirectReturnBounds.olean", source.name])
        audit_source = "module\nprelude\npublic import DirectReturnBounds\n\n" + "".join(
            f"#print axioms DirectReturnBounds.{name}\n" for name in NAMES)
        (work / "Audit.lean").write_text(audit_source)
        audited = run(["lean", *flags, "Audit.lean"])
        for name in NAMES:
            line = next(x for x in audited.splitlines() if f"'DirectReturnBounds.{name}'" in x)
            if "does not depend on any axioms" in line:
                continue
            axioms = line.split("[", 1)[1].rstrip("]").split(", ")
            if set(axioms) - {"propext", "Quot.sound", "Classical.choice"}:
                raise RuntimeError("unexpected axiom: " + line)
        replay = run(["leanchecker", "--fresh", "-v", "DirectReturnBounds"])
        if "replaying DirectReturnBounds with --fresh" not in replay:
            raise RuntimeError("unrecognized fresh checker output: " + replay)
        result = {
            "session": "sess-20261208-2237-8516",
            "source_commit": args.source_commit, "source_path": "lemmas/DirectReturnBounds.lean",
            "scope": "The two pairs of congruences imply the reported lower bound or a proper divisor, for every natural q. Both numerical endpoints meet their congruences. Endpoint primality is separate.",
            "sha256": {p.name: sha256(p) for p in [source, work / "DirectReturnBounds.olean"]},
            "toolchain": version.strip(), "audit_source": audit_source, "commands": commands,
        }
    args.receipt.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
