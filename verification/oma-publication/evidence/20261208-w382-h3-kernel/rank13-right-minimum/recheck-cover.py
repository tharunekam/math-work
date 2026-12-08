"""Recheck the exact 713-core optimum and the witnesses from the canonical Git object."""
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
main_blob = "a3134c7cdd70ae970bfc1d369b4e4cfa86fc3b28"
canonical = subprocess.check_output(["git", "cat-file", "blob", main_blob]).decode()
pattern = r"checkedHints ⟨(\d+), (\d+), (0x[0-9a-f]+)⟩ \(by decide \+kernel\)"
entries = [(int(w), int(d), h) for w, d, h in re.findall(pattern, canonical)]
assert len(entries) == 1983
inventory = json.loads((root.parent / "rank13-physical-prefixes/partition.json").read_bytes())["all_490_words"]
reverse = lambda n: int(f"{n:045b}"[::-1], 2)
words = sorted({x for w in inventory for x in (w, reverse(w))})
options = [[i for i, (core, _, _) in enumerate(entries) if word & core == core] for word in words]
forced = {c[0] for c in options if len(c) == 1}
missing = [i for i, c in enumerate(options) if forced.isdisjoint(c)]
assert len(inventory) == 490 and len(words) == 980
assert len(forced) == 712 and len(missing) == 2
extra, = set(options[missing[0]]) & set(options[missing[1]])
assert extra == 1716
necessary = forced | {extra}
assert len(necessary) == 713
actual = {}
for bank in sorted(root.glob("RightBank*.lean")):
    for idx, word, depth, hints in re.findall(r"def core(\d+) : ProvedWord := " + pattern, bank.read_text(encoding="utf-8")):
        i = int(idx)
        assert i not in actual and entries[i] == (int(word), int(depth), hints)
        actual[i] = bank.name
assert necessary == set(actual)
manifest = json.loads((root / "minimum-cover.json").read_bytes())
pairs = list(zip(*manifest["words_and_core_indices"]))
assert list(pairs[0]) == words
assert all(core in necessary and core in choices for core, choices in zip(pairs[1], options))
declared = [(int(w), int(i)) for w, i in re.findall(r"⟨(\d+), core(\d+)⟩", (root / "CompleteRight13.lean").read_text(encoding="utf-8"))]
assert declared == list(zip(*pairs))
print("EXACT_RANK13_MINIMUM", json.dumps({"oriented_words": len(words), "all_source_cores": len(entries), "uniquely_forced": len(forced), "extra": extra, "minimum": len(necessary), "checked_hint_payloads": len(actual), "distinct_modules": len(set(actual.values()))}), flush=True)
