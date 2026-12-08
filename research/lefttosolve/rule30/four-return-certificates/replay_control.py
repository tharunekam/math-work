"""Replay the kernel checks for the completed controlled-strip modules.

Run with Lean 4.33.1 on PATH; the verified core modules below need only Init.
The script uses a fresh object directory and resolves imports within this packet.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = {
    "ControlMonomials": 4,
    "ControlCharacter": 5,
    "ControlSpan": 4,
    "IdleBlock": 6,
    "PascalDerivative": 1,
    "ControlShearSemantics": 3,
    "PulsePropagation": 3,
    "ControlCommutator": 4,
    "ControlSubstitution": 3,
    "DrivenPascal": 1,
    "PhysicalANF": 2,
    "LegalNormalForms": 3,
    "WordSubstitution": 4,
    "ControlGroupNormalForm": 3,
    "FiniteControlAction": 3,
    "WordCharacterCoordinates": 2,
    "FaithfulControl": 4,
    "CharacterPairing": 3,
    "ExactWidthTwo": 4,
    "PhysicalStrip": 4,
    "DyadicGate": 3,
    "MeasuredNormalForm": 3,
    "PhysicalMaskBridge": 3,
    "PhysicalGateNecessity": 3,
    "PhysicalSpanning": 1,
    "DrivenMapNormal": 4,
    "LegalMaskCount": 4,
    "DrivenWordCoordinates": 2,
    "ControlsDetectCharacters": 2,
    "AffinePhysicalSpanning": 1,
    "DyadicClockPadding": 1,
    "LegalMaskDistinct": 2,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    lean = shutil.which("lean")
    if lean is None:
        raise RuntimeError("Lean 4.33.1 is required on PATH")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise RuntimeError(f"Unexpected compiler: {version}")
    with tempfile.TemporaryDirectory(prefix="rule30-control-") as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
        count = 0
        for module, audits_expected in MODULES.items():
            source = ROOT / (module + ".lean")
            receipt = json.loads((ROOT / "native-control-4.33.1" / (module + ".json")).read_text())
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            if digest != receipt["file_sha256"]:
                raise RuntimeError(f"Source no longer matches recorded digest: {module}")
            proc = subprocess.run(
                [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                 "--root=" + str(ROOT), "-o", str(Path(tmp, module + ".olean")), str(source)],
                cwd=ROOT, env=env, capture_output=True, text=True, check=False,
            )
            if proc.returncode:
                raise RuntimeError(f"{module} returned {proc.returncode}\n{proc.stdout}{proc.stderr}")
            lines = [s for s in proc.stdout.splitlines() if s.startswith("'")]
            if len(lines) != audits_expected:
                raise RuntimeError(f"Expected {audits_expected} audited theorems for {module}: {lines!r}")
            for line in lines:
                match = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", line)
                if match:
                    axioms = {x.strip() for x in match[1].split(",") if x.strip()}
                    if not axioms <= ALLOWED:
                        raise RuntimeError(f"Unexpected axiom: {line}")
                elif not re.fullmatch(r"'[^']+' does not depend on any axioms", line):
                    raise RuntimeError(f"Unrecognized kernel report: {line}")
            count += len(lines)
            print(f"{module} passed {len(lines)} audits", flush=True)
        print(f"{len(MODULES)} clean source-bound modules; {count} audited declarations")


if __name__ == "__main__":
    main()
