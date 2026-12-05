"""Query compact PR-head indices and verify them against previously checked exact-path extracts."""
from pathlib import Path
import argparse
import gzip
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("index", type=Path)
parser.add_argument("prefix")
parser.add_argument("--baseline", type=Path, help="Directory of signed-archive family extracts")
args = parser.parse_args()
matches = {}
total_heads = 0
for shard in sorted(args.index.glob("*.json.gz")):
    with gzip.open(shard) as source:
        index = json.load(source)
    total_heads += len(index["heads"])
    current = {}
    for path, blob, hexmask in index["paths"]:
        if not path.split("/", 1)[1].startswith(args.prefix):
            continue
        bits = int(hexmask, 16)
        if bits.bit_length() > len(index["heads"]):
            raise ValueError("Bitmap refers to an unknown head")
        heads = set()
        while bits:
            lowest = bits & -bits
            heads.add(index["heads"][lowest.bit_length()-1][0])
            bits ^= lowest
        current[path, blob] = heads
        matches.setdefault((path, blob), set()).update(heads)
    if args.baseline:
        archive = args.baseline / (str(index["source_id"])+".json")
        original = json.loads(archive.read_text())
        assert index["archive_sha256"] == original["archive"]["sha256"]
        expected = {(row["path"],row["blob"]):set(row["prs"]) for row in original["matches"]
                    if row["path"].split("/",1)[1].startswith(args.prefix)}
        assert expected == current, str(shard)
print(json.dumps({"confirmed_head_records":total_heads,
                  "matches":[{"path":p,"blob":b,"head_records":sorted(h)} for (p,b),h in sorted(matches.items())]},
                 separators=(",",":")))
