"""Connect the immutable numeric row modules to the genuine registered W114 checker.

The numeric evaluator lives in its own module. Historical row proof sources can be
compiled unchanged. The equality proof is appended to W114's real ZeroThree module
so it has access to that module's private classifier implementation.
"""
import argparse
import hashlib
import re
from pathlib import Path

from catalogue import WRAPPERS
from stage_transport import CLASSIFIER_NAMES, CORE_SHA256, W114_SHA256, definition

SOURCE = Path(__file__).resolve().parent
OLD_SOURCE = Path("research/math-fleet/workers/w406/positive")
W114_SOURCE = Path("research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development/ZeroThree.lean")
OLD_NAT = "061cefd6c148285409f4d8c49ff52e58fd47891c51a2f8343be012ef45c521ae"

def checked(text, expected):
    if hashlib.sha256(text.encode()).hexdigest() != expected:
        raise ValueError(f"unexpected input; required SHA256 {expected}")
    return text

def rename(source):
    source = re.sub(r"\bPositiveNat\b", "ArchivedNat", source)
    return re.sub(r"\bCanonicalNat\b", "PositiveNat", source)

def stage(archived, w114, output):
    original_nat = checked((archived / OLD_SOURCE / "PositiveNat.lean").read_text(), OLD_NAT)
    agreement = (SOURCE / "ArchiveAgreement.lean.inc").read_text()
    archived_nat = "import MathFleet.W406.PositiveNat\n" + rename(original_nat + agreement)
    original_zero = checked((w114 / W114_SOURCE).read_text(), W114_SHA256)
    samples = (archived / OLD_SOURCE / "PositiveSamples.lean").read_text()
    if samples.count("private def factors47") != 1:
        raise ValueError("ambiguous catalogue wrapper boundary")
    core = checked(samples.partition("private def factors47")[0].rstrip() + "\n" + WRAPPERS, CORE_SHA256)
    for name in CLASSIFIER_NAMES:
        if definition(core, name) != definition(original_zero, name):
            raise ValueError(f"original classifier mismatch at {name}")
    core = rename(core)
    # Only these four declarations must be nameable from another Lean file.
    # Preserve their complete executable bodies and every classifier constant.
    for name in ("powMod", "isCompSlow", "w47Residual", "isComp"):
        source = re.compile(r"^private def " + name + r"\b", re.MULTILINE)
        core, n = source.subn("def " + name, core)
        if n != 1:
            raise ValueError(f"missing archived classifier declaration {name}")
    witness = rename((SOURCE / "CatalogueTransport.lean.inc").read_text())
    official = "import MathFleet.W406.CatalogueCore\n" + original_zero + "\n" + witness
    modules = {"MathFleet/W406/ArchivedNat.lean": archived_nat,
               "MathFleet/W406/CatalogueCore.lean": core,
               "MathFleet/W114/ZeroThree.lean": official,
               "MathFleet/W406/PositiveForest.lean": (SOURCE / "PositiveForest.lean").read_text()}
    for path, content in modules.items():
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content)
    return modules

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path, help="math-work at original W406 529b1226")
    p.add_argument("w114", type=Path, help="math-work at original W114 65636a52")
    p.add_argument("output", type=Path, help="staged Lean module root")
    args = p.parse_args()
    for path, source in stage(args.archive, args.w114, args.output).items():
        print(hashlib.sha256(source.encode()).hexdigest(), path)
