"""Prepare wall lemmas against either the full pinned sibling or comparison excerpts."""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("upstream", type=Path)
parser.add_argument("--comparison", action="store_true")
args = parser.parse_args()
worker = Path(__file__).resolve().parent
receipt = json.loads((worker / "WALL-CUTS-CHECK.json").read_text())
upstream = args.upstream.read_text()
source = (worker / receipt["source_path"]).read_text()
def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

if digest(upstream) != receipt["upstream_file_sha256"]:
    raise SystemExit("The upstream sibling differs from the pinned source.")
if digest(source) != receipt["source_sha256"]:
    raise SystemExit("The wall proof differs from the checked source.")
source = source.removeprefix("import UpstreamMelchiorR22H1")
if args.comparison:
    lines = upstream.split("\n")
    blocks = ["\n".join(lines[a-1:b]) for a,b in
              receipt["upstream_comparison_line_ranges_inclusive"]]
    upstream = (receipt["comparison_header"] + "\n\n".join(blocks) +
                receipt["comparison_footer"])
queries = "\n".join("#print axioms " + n for n in receipt["audited_declarations"])
result = upstream + "\n" + source + "\n" + queries + "\n"
if args.comparison and digest(result) != receipt["comparison_file_sha256"]:
    raise SystemExit("The generated comparison input differs from the audited input.")
print(result, end="")
