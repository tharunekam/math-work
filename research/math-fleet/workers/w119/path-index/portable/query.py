"""Find an exact proof, disproof, reduction or a whole family in the archived upstream PR heads."""
from pathlib import Path
import argparse
import json
import lzma

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("index", type=Path)
parser.add_argument("stem", help="Problem stem without directory and .lean suffix")
parser.add_argument("--exact", action="store_true", help="Return only the supplied stem and its .disproof form")
args = parser.parse_args()
with lzma.open(args.index) as stream:
    index = json.load(stream)
assert index["schema"] == 1
rows = []
for path, blob, pattern in index["paths"]:
    stem = path.split("/",1)[1].removesuffix(".lean")
    if args.exact:
        matched = stem in {args.stem, args.stem + ".disproof"}
    else:
        matched = stem == args.stem or stem.startswith(args.stem+".")
    if not matched:
        continue
    bits = int(index["patterns"][pattern],16)
    heads = []
    while bits:
        first = bits & -bits
        head = index["heads"][first.bit_length()-1]
        heads.append({"pr":head[0],"commit":head[1]})
        bits ^= first
    rows.append({"path":path,"blob":blob,"head_records":heads})
print(json.dumps({"archived_head_records":len(index["heads"]),"matches":rows},separators=(",",":")))
