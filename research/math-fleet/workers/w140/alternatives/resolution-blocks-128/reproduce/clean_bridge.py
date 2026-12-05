"""Remove unused named lemmas and the historical example sign list from the W40 template."""
import argparse
from pathlib import Path
import re

def prune(source):
    regions = [
        ("theorem prefix3_intro ", "theorem packet_no_alternation ",
         ["prefix3_intro", "prefix4_extend", "prefix5_extend", "true5_forbidden", "false6_forbidden"]),
        ("def fixedUnits :", "inductive Rule where",
         ["fixedUnits", "fixedUnits_hold", "unitsHold_append"]),
    ]
    removed = []
    for first, following, names in regions:
        start = source.index(first)
        end = source.index(following, start)
        span = source[start:end]
        if re.findall(r"^(?:theorem|def) (\w+)", span, re.M) != names or "@[" in span:
            raise ValueError("upstream geometric bridge declarations changed")
        source = source[:start] + source[end:]
        removed.extend(names)
    for name in removed:
        if re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", source):
            raise ValueError(f"retained source still refers to {name}")
    return source

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(prune(args.source.read_text()))
