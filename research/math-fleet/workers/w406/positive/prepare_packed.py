"""Register the natural positive evaluator inside W114's compact certified packet.

The packet bytes, cuts, cursor jumps and zero checker are W114's originals.
Only the positive-price decision and its proof of soundness change. The module
keeps the native public verifyMixedChunk signature used by Branch47Upper.
"""
import hashlib
from pathlib import Path
import re

from prepare import RUN, repair_branch61_classifier, replace_once
from render_outer import render as render_outer

SOURCE = Path(__file__).resolve().parent
ORIGINAL = "d17316c3fb99f6d6b45232843dc51624c017aebda8b082789f98b170dd1a0740"
ADAPTED = "0521aa03fa37b2b35cb461001ec2f6fc4b551bed3f55fee91ca9a5de3221e375"
PACKET = "MathFleet.W114.Forest47"
DEV = RUN / "development"
LOCAL_IMPORT = re.compile(r"^import (MathFleet\.W(?:114|406)\.[A-Za-z][A-Za-z_0-9.]*)$", re.MULTILINE)

def digest(source):
    return hashlib.sha256(source.encode()).hexdigest()

def checked_source(original):
    if digest(original) != ORIGINAL:
        raise ValueError("unexpected immutable W114 mixed forest")
    adapted = (SOURCE / "PackedPositive47.lean").read_text()
    if digest(adapted) != ADAPTED:
        raise ValueError("unexpected natural positive packet implementation")
    # Verify the entire public theorem declaration, including every stream
    # cursor argument and the original registered Derives family.
    marker = "theorem verifyMixedChunk "
    if original.count(marker) != 1 or adapted.count(marker) != 1:
        raise ValueError("ambiguous original verifier")
    if original.partition(marker)[2] != adapted.partition(marker)[2]:
        raise ValueError("original mixed-chunk theorem signature or conclusion changed")
    return adapted

def compact_overlay(staged, workers):
    """Install into a private copy of W114's development tree before final assembly.

    Call after W406's zero modules and ProofSort are staged. The original W114
    one-file assembler sees local W114 import paths; the definitions retain
    their real W406 Lean namespaces.
    """
    original = workers / "w114/runs/20261205-erdos1052-43-certificate/development"
    evidence = workers.parents[2]
    if not (evidence / DEV).samefile(original):
        raise ValueError("expected the math-work research/math-fleet/workers layout")
    staged = staged.resolve()
    if staged == original.resolve():
        raise ValueError("expected a private development staging directory")
    repair_branch61_classifier(staged / "ZeroThree.lean")
    def local_imports(text):
        return re.sub(r"^import MathFleet\.W406\.", "import MathFleet.W114.", text, flags=re.MULTILINE)
    for name in ("PositiveNat", "PositiveBudget", "PositiveWeights", "PositiveReflection"):
        body = (SOURCE / (name + ".lean")).read_text()
        (staged / (name + ".lean")).write_text(local_imports(body))
    generated = staged / "PositiveGenerated.lean"
    body = generated.read_text()
    for before, after in (("      simp [y]", "      simp [y, candidate]"),
                          ("apply PositiveFast.derive_of_checked (cs :=",
                           "apply PositiveFast.derive_of_checked (p := p) (cs :=")):
        if before in body:
            body = replace_once(body, before, after)
        elif body.count(after) != 1:
            raise ValueError("unknown positive generator source")
    generated.write_text(body)
    fast = staged / "PositiveFast.lean"
    benchmark = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 8000000 in\ntheorem row47"
    official_fast = (original / "PositiveFast.lean").read_text()
    if official_fast.count(benchmark) != 1:
        raise ValueError("unexpected original positive benchmark boundary")
    generic_fast = official_fast.partition(benchmark)[0] + "end MathFleet.W114.PositiveFast\n"
    if fast.read_text() not in {official_fast, generic_fast}:
        raise ValueError("existing fast-bounds edits need reconciliation")
    fast.write_text(generic_fast)
    mixed = staged / "Forest47.lean"
    registered = checked_source((original / "Forest47.lean").read_text())
    if mixed.read_text() not in {(original / "Forest47.lean").read_text(), local_imports(registered)}:
        raise ValueError("existing mixed-packet edits need reconciliation")
    mixed.write_text(local_imports(registered))
    outer = render_outer(evidence, compact=True)
    outer = outer.replace("MathFleet.W406.ReflectedOuter", "MathFleet.W114.SmallForest")
    (staged / "SmallForest.lean").write_text(local_imports(outer))

def append_request(evidence, modules):
    """Add only missing modules, in import order, to W114's existing canonical request."""
    known = {entry["name"] for entry in modules}
    active = set()
    def add(name):
        if name in known:
            return
        if name in active:
            raise ValueError(f"cyclic packet import {name}")
        active.add(name)
        leaf = name.rsplit(".", 1)[1]
        path = DEV / (leaf + ".lean")
        original = (evidence / path).read_text()
        if name == PACKET:
            source = checked_source(original)
            path = DEV / "W406NaturalPacket47.lean"
            (evidence / path).write_text(source)
        else:
            override = SOURCE.parent / "zero/modules" / (leaf + ".lean")
            if name.startswith("MathFleet.W114.") and override.is_file():
                source = override.read_text()
                path = DEV / ("W406Packed_" + leaf + ".lean")
                (evidence / path).write_text(source)
            else:
                source = original
        for dependency in LOCAL_IMPORT.findall(source):
            add(dependency)
        reports = [name + ".verifyZeroChunk", name + ".verifyMixedChunk"] if name == PACKET else []
        modules.append({"name": name, "path": str(path), "axioms": reports})
        known.add(name)
        active.remove(name)
    add(PACKET)
