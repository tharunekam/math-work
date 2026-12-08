"""Rebuild the integer-word endpoint and Euler implications using stock Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULES = ("PrimePathEndpointWords", "PrimePathWordEuler", "PrimePathWordClassification")
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
THEOREMS = (
    "PrimePathEndpointWords.to_three", "PrimePathEndpointWords.to_eleven",
    "PrimePathEndpointWords.to_fortythree", "PrimePathEndpointWords.to_thirteen",
    "PrimePathWordEuler.at_three", "PrimePathWordEuler.at_five",
    "PrimePathWordEuler.at_seven", "PrimePathWordEuler.from_seven",
    "PrimePathWordClassification.classify",
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(target):
    records = []
    hashes = {}
    with tempfile.TemporaryDirectory() as scratch:
        stage = Path(scratch)
        path = os.pathsep.join(filter(None, [str(stage), os.environ.get("LEAN_PATH")]))
        env = dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1")

        def run(*cmd):
            proc = subprocess.run(cmd, cwd=stage, env=env, text=True, capture_output=True)
            records.append(dict(argv=cmd, exit_code=proc.returncode, stdout=proc.stdout, stderr=proc.stderr))
            if proc.returncode:
                raise RuntimeError(f"{cmd} returned {proc.returncode}\n{proc.stdout}{proc.stderr}")
            return proc.stdout

        version = run("lean", "--version").strip()
        if "4.33.1" not in version or VERSION not in version:
            raise ValueError(f"Unexpected compiler: {version}")
        for module in MODULES:
            filename = module + ".lean"
            source = ROOT / "lemmas" / filename
            shutil.copyfile(source, stage / filename)
            run("lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", module+".olean", filename)
            run("leanchecker", "--verbose", module)
            hashes[module] = dict(source_sha256=sha(stage/filename), object_sha256=sha(stage/(module+".olean")))
        shutil.copyfile(HERE/"Audit.lean", stage/"Audit.lean")
        out = run("lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "Audit.lean")
        reports = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out))
        if set(reports) != set(THEOREMS) or any(v!="propext, Quot.sound" for v in reports.values()):
            raise ValueError(f"Unexpected axiom audit: {out}")
        data = dict(compiler=version, verdict="passed", modules=hashes, audit_sha256=sha(stage/"Audit.lean"),
                    commands=records, axiom_reports=reports)
        target.write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    replay(parser.parse_args().receipt)
