"""Compare every generated member of phase 0-0-1 to its independent V8 export before Lean."""
from hashlib import sha256
import json
from pathlib import Path
import sys


def main():
    family, generated = map(Path, sys.argv[1:3])
    pilot = json.loads((family / "kernel/checker-source-pilot.json").read_text())
    assembly = json.loads((generated / "assembly.json").read_text())
    audit = json.loads((generated / "declarations.json").read_text())
    hashes = assembly["source_sha256"]
    generic = {"WeightedCover", "Transport"}
    if (pilot["phase"] != "0-0-1" or assembly["complete_sources"]
            or assembly["generated_seven"] != [pilot["phase"]]
            or set(hashes) != set(pilot["hashes"]) | generic
            or len(pilot["hashes"]) != pilot["modules"]
            or sum(len(audit[m]) for m in pilot["hashes"]) != pilot["declarations"]
            or set(assembly["used_eleven"]) != set(pilot["six_source_hashes"])):
        raise ValueError("wrong 151 first-phase inventory")
    for label, digest in pilot["six_source_hashes"].items():
        if sha256((family / "seed" / (label+".json")).read_bytes()).hexdigest() != digest:
            raise ValueError("integer certificate drift: " + label)
    for module, digest in pilot["hashes"].items():
        if hashes[module] != digest or sha256((generated / (module+".lean")).read_bytes()).hexdigest() != digest:
            raise ValueError("generated Lean bytes differ: " + module)
    print("original complete source phase", pilot["modules"], pilot["declarations"], flush=True)


if __name__ == "__main__":
    main()
