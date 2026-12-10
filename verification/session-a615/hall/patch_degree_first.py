"""Run after patch_search.py: select cheap degree contradictions before Hall leaves.

Use this ordering only in 'extras hall' mode. In 'overtail', the overgraph search
changes candidate masks and must not be deferred past the split selection.
"""
from pathlib import Path
import argparse
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("input", type=Path)
p.add_argument("output", type=Path)
args = p.parse_args()
text = args.input.read_text()
guard = "        if(over && !graph.possibleBalls(choices,overTail,hall,threshold,reason)){emit(reason);redirected++;return;}\n"
split = "        if(partial){"
assert text.count(guard) == text.count(split) == 1
text = text.replace(guard, "").replace(split, guard + split)
args.output.write_text(text)
