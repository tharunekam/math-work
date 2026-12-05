"""Check every ID-to-pattern wrapper and compute hashes for all reusable Lean modules."""
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from emit_indexed_six import FIRST, END, SHARDS, generate, span


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    found = []
    hashes = {}
    names = []
    for shard in [*range(SHARDS), "all"]:
        with TemporaryDirectory() as temp:
            output = Path(temp)
            generate(args.certificates, output, shard)
            for source in sorted(output.glob("*.lean")):
                raw = source.read_bytes()
                text = raw.decode()
                if source.name in hashes:
                    raise ValueError("duplicate generated module")
                hashes[source.name] = sha256(raw).hexdigest()
                if source.stem.startswith("SixFPage"):
                    ids = list(map(int,re.findall(r"theorem actual(\d+) : impossibleAt \d+ := by", text)))
                    start = int(source.stem.removeprefix("SixFPage"))
                    lo, hi = span(shard)
                    if ids != list(range(start,min(start+8,hi))) or not lo <= start < hi:
                        raise ValueError("irregular wrapper IDs")
                    if "#print axioms Erdos132.Coverage.SixForbidden.page" not in text:
                        raise ValueError("missing block audit")
                    old = re.findall(r"#print axioms Erdos132.FullSixPattern\.(P[\d_]+\.impossible)", text)
                    if len(old) != len(ids):
                        raise ValueError("missing determinant identity")
                    names.extend("Erdos132.CompactPattern."+name for name in old)
                    found.extend(ids)
    if sorted(found) != list(range(FIRST, END)) or len(set(names)) != END-FIRST:
        raise ValueError("missing or repeated algebraic certificate")
    result = {"catalogue_interval": [FIRST, END-1], "patterns": len(names),
              "generated_pages": sum(k.startswith("SixFPage") for k in hashes),
              "aggregate_modules": len(hashes), "names_sorted_sha256": sha256(("\n".join(sorted(names))+"\n").encode()).hexdigest(),
              "source_sha256": dict(sorted(hashes.items())),
              "scope": "Independent reproducibility check of every generated Lean source and ID. Kernel acceptance of the aggregate requires the checked workflow."}
    args.output.write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    main()
