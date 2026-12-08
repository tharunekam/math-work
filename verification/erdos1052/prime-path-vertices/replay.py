"""Rebuild the four prime-path word and vertex classifications using stock Lean 4.33.1."""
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
MODULES = (
    "UnarySupplierPath", "BranchPathGain", "BranchMultiplierInterval", "BranchPathTail",
    "PrimePathBarrier", "PrimePathEulerLoss", "PrimePathFiniteEuler", "PrimePathBound",
    "PrimePathExamples", "PrimePathCyclotomic", "PrimePathSingleTerminal", "PrimePathSeedBounds",
    "PrimePathSharpness", "PrimePathAllExponents", "PrimePathFour",
    "PrimePathTwo", "PrimePathClassification", "PrimePathEndpointWords", "PrimePathWordEuler",
    "PrimePathWordClassification", "PrimePathVertexBridge", "PrimePathThreeVertices",
)
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
THEOREMS = (
    "PrimePathEndpointWords.to_three", "PrimePathEndpointWords.to_eleven",
    "PrimePathEndpointWords.to_fortythree", "PrimePathEndpointWords.to_thirteen",
    "PrimePathWordEuler.at_three", "PrimePathWordEuler.at_five",
    "PrimePathWordEuler.at_seven", "PrimePathWordEuler.from_seven",
    "PrimePathWordClassification.classify", "PrimePathVertexBridge.all_multiplier_words_iff",
    "PrimePathVertexBridge.all_vertex_lists",
)
CAP_THEOREMS = (
    "PrimePathSeedBounds.prime_path_cap", "PrimePathSeedBounds.seven_seed_caps",
    "PrimePathSharpness.bypass_vertices", "PrimePathSharpness.euler_telescopes",
    "PrimePathSharpness.bypass_ratio", "PrimePathSharpness.cofinal_below_cap",
)
CLOSED_THEOREMS = (
    "PrimePathThreeVertices.all_multiplier_words_iff", "PrimePathThreeVertices.all_vertex_lists",
    "PrimePathThreeVertices.three_vertices_iff", "PrimePathThreeVertices.three_vertex_lists",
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
        reports = {}
        audit_hashes = {}
        for audit, expected, allowed in (
            ("Audit.lean", THEOREMS, "propext, Quot.sound"),
            ("CanonicalAudit.lean", CLOSED_THEOREMS, "propext, Classical.choice, Quot.sound"),
            ("CapsAudit.lean", CAP_THEOREMS, "propext, Classical.choice, Quot.sound"),
        ):
            shutil.copyfile(HERE / audit, stage / audit)
            out = run("lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", audit)
            current = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out))
            expected_reports = dict.fromkeys(expected, allowed)
            if audit == "CapsAudit.lean":
                expected_reports["PrimePathSharpness.euler_telescopes"] = "propext, Quot.sound"
            if current != expected_reports:
                raise ValueError(f"Unexpected axiom audit for {audit}: {out}")
            reports.update(current)
            audit_hashes[audit] = sha(stage / audit)
        data = dict(compiler=version, verdict="passed", modules=hashes, audit_sha256=audit_hashes,
                    commands=records, axiom_reports=reports)
        target.write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    replay(parser.parse_args().receipt)
