"""Add the convex-order and planar conclusion to the exact original four-case proof."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def extend(stage, source, result):
    manifest = json.loads((stage / "manifest.json").read_bytes())
    original = manifest["modules"]
    assert len(original) == 23 and original[0] == "E107Geometry"
    early = ["ChainPoints", "JoinedOrientation", "FourOutcomes", "Apex"]
    counts = dict(ChainPoints=6, JoinedOrientation=5, FourOutcomes=4, Apex=4, PlanarHexagon=3)
    for module, count in counts.items():
        name = module + ".lean"
        data = (source / name).read_bytes()
        declarations = re.findall(rb"(?m)^#print axioms ([\w.]+)$", data)
        assert len(declarations) == len(set(declarations)) == count
        assert not re.search(rb"(?m)^\s*(?:axiom|sorry|admit)\b", data)
        (stage / name).write_bytes(data)
        manifest["generated"][module] = sha256(data).hexdigest()
    manifest["modules"] = original[:1] + early + original[1:] + ["PlanarHexagon"]
    assert len(manifest["modules"]) == len(set(manifest["modules"])) == 28
    encoded = (json.dumps(manifest, indent=2) + "\n").encode()
    (stage / "manifest.json").write_bytes(encoded)
    (result / "staging.json").write_bytes(encoded)


if __name__ == "__main__":
    extend(*(Path(arg) for arg in sys.argv[1:]))
