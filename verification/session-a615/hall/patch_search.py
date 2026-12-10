"""Patch the original W878 diagnostic search with partial-layer Hall witnesses."""
from pathlib import Path
import argparse
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("original", type=Path)
p.add_argument("output", type=Path)
args = p.parse_args()
text = args.original.read_text()
for old, new in [
    ("if(pop(layer)==6)", "if(0 < pop(layer) && pop(layer) <= 6)"),
    ("subset<64", "subset<(1u<<at)"),
    ("code=30000+35*s+v;", "code=30000+64*(35*s+v)+subset;"),
]:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
args.output.write_text(text)
