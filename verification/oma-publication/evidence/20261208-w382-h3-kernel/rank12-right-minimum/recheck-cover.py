"""Rebuild the physical right-core incidence matrix directly from the original Lean proof."""
import json
import re
import subprocess
from pathlib import Path

base = Path(__file__).resolve().parent
manifest = json.loads((base / "minimum-cover.json").read_bytes())
raw = subprocess.check_output(["git", "cat-file", "blob", manifest["original_lean_blob"]]).decode()
pattern = r"checkedHints ⟨(\d+), (\d+), (0x[0-9a-f]+)⟩ \(by decide \+kernel\)"
original = [(int(w), int(d), hints) for w, d, hints in re.findall(pattern, raw)]
assert len(original) == 1983 and len({w for w, _, _ in original}) == 1983
rank12 = json.loads((base.parent / "rank12-balanced-frontier/partition.json").read_bytes())["source_words"]
rank13 = json.loads((base.parent / "rank13-physical-prefixes/partition.json").read_bytes())["all_490_words"]
rank13_manifest = json.loads((base.parent / "rank13-right-minimum/minimum-cover.json").read_bytes())
rank13_cores = {i for w, i in rank13_manifest["words_and_core_indices"]}
reverse = lambda w: int(f"{w:045b}"[::-1], 2)
words = sorted({u for w in rank12 for u in (w, reverse(w))})
assert len(rank12) == 1378 and len(words) == 1850

def extenders(word):
    return [i for i, (core, _, _) in enumerate(original) if word & core == core]

options = {w: extenders(w) for w in words}
forced = {v[0] for v in options.values() if len(v) == 1}
uncovered = [(w, v) for w, v in options.items() if forced.isdisjoint(v)]
assert sum(len(v) == 1 for v in options.values()) == 1788 and len(forced) == 1305
assert uncovered == [(32556044127463, [1753, 1758])]
chosen = forced | {1753}
assert len(chosen) == 1306 and len(chosen & rank13_cores) == 82
assignments = manifest["words_and_core_indices"]
assert [w for w, _ in assignments] == words
assert {i for w, i in assignments} == chosen and all(i in options[w] for w, i in assignments)
new = {}
for f in sorted(base.glob("TwelveBank*.lean")):
    for idx, word, depth, hints in re.findall(r"def core(\d+) : ProvedWord := " + pattern, f.read_text(encoding="utf-8")):
        i = int(idx)
        assert i not in new and original[i] == (int(word), int(depth), hints)
        new[i] = f.name
assert set(new) == chosen - rank13_cores and len(set(new.values())) == 18
declarations = re.findall(r"⟨(\d+), (_root_\.OMA\.Erdos142\.Omission\.RankThirteen\.)?core(\d+)⟩",
                          (base / "CompleteRight12.lean").read_text(encoding="utf-8"))
assert [(int(w), int(i)) for w, _, i in declarations] == [tuple(a) for a in assignments]
assert all(bool(qualifier) == (int(i) in rank13_cores) for _, qualifier, i in declarations)

def legal(word):
    assert 0 <= word < 1 << 45 and word.bit_count() == 23
    return all(not (word & (word >> d) & (word >> (2*d)) & (word >> (3*d))) for d in range(1, 15))

all_witnesses = manifest["all_three_ranks"]["one_unique_extender_witness_per_core"]
assert [i for i, w in all_witnesses] == list(range(1983))
assert all(legal(w) and extenders(w) == [i] for i, w in all_witnesses)
assert all(legal(w) for w in words) and len(rank13) == 490
print("EXACT_RIGHT_COVER", json.dumps({"rank12_directions": 1378, "rank12_orientations": 1850,
      "rank12_minimum": len(chosen), "new_checked_hint_sources": len(new), "rank13_reuse": 82,
      "full_inclusion_lower_bound": len(all_witnesses)}), flush=True)
