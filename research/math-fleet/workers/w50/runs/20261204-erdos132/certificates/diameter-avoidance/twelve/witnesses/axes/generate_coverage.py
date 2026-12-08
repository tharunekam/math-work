"""Generate compact Lean kernel pages and the exhaustive seven-digit coverage theorem."""

import argparse
import json
import sys
from pathlib import Path

WITNESSES = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(WITNESSES))
from circular_hints import classify

CHUNK = 32
PAGE = 512
SHAPES = (("hex", "H", 4), ("hept", "P", 5))


def checked_sources(output, chart, letter, radix, hints):
    assert len(hints) == radix**7
    blocks = []
    for start in range(0, len(hints), PAGE):
        chunk = hints[start:start+PAGE]
        assert all(0 <= hint < 2048 for hint in chunk)
        name = f"AxisCoverage{letter}{len(blocks):03d}"
        imports = ["FourCoefficient", "CappedSparseRows", "CappedAxisMasks", "CappedAxisWords", "CappedAxisPages"]
        source = "module\nprelude\npublic import CappedAxisPages\n"
        source += "\n".join("import all "+dep for dep in imports)+"\n@[expose] public section\n"
        source += f"namespace Erdos132.CappedAxisWords.{name}\nset_option maxRecDepth 300000\nset_option maxHeartbeats 0\n"
        offsets = list(range(0,len(chunk),CHUNK))
        for i in offsets:
            segment = chunk[i:i+CHUNK]
            packed = sum(v << (11*j) for j,v in enumerate(segment))
            assert segment == [(packed>>(11*j)) % 2048 for j in range(len(segment))]
            source += f"private def hints{i} : Array Nat := #[{hex(packed)}]\n"
            source += f"private theorem ok{i} : page .{chart} {start+i} {len(segment)} hints{i} = true := by decide +kernel\n"
        high = start+len(chunk)
        source += f"theorem covered (w : Nat) (lo : {start} ≤ w) (hi : w < {high}) : ∃ h, checkHint .{chart} w h = true := by\n"
        for i in offsets[:-1]:
            source += f"  by_cases lt{i} : w < {start+i+CHUNK}\n"
            source += f"  · exact page_word hints{i} ok{i} (by omega) (by omega)\n"
        i = offsets[-1]
        source += f"  exact page_word hints{i} ok{i} (by omega) (by omega)\n"
        source += f"end Erdos132.CappedAxisWords.{name}\n#print axioms Erdos132.CappedAxisWords.{name}.covered\n"
        (output/f"{name}.lean").write_text(source)
        blocks.append((name,start,len(chunk)))
    return blocks

def dispatch(blocks, indent):
    if len(blocks) == 1:
        name, _, _ = blocks[0]
        return indent + f"exact {name}.covered w (by omega) (by omega)\n"
    mid = len(blocks) // 2
    cut = blocks[mid][1]
    result = indent + f"by_cases cut{cut} : w < {cut}\n"
    for group in (blocks[:mid], blocks[mid:]):
        branch = dispatch(group, indent + "  ")
        result += indent + "· " + branch[len(indent) + 2:]
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    bank = (WITNESSES.parent / "CappedStarBank.lean").read_text()
    certificates = [json.loads(line) for line in
                    (WITNESSES / "sparse-star-certificates.jsonl").read_text().splitlines()]
    groups = {}
    imports = []
    for chart, letter, radix in SHAPES:
        _, _, hints = classify(bank, certificates, chart)
        blocks = checked_sources(args.output, chart, letter, radix, hints)
        groups[chart] = blocks
        imports.extend(f"import {name}" for name, _, _ in blocks)

    source = "\n".join(imports) + "\n\nnamespace Erdos132.CappedAxisWords\n"
    source += "open Erdos132.CappedSparseRows (Shape)\n\n"
    for chart, _, radix in SHAPES:
        source += f"theorem covers_{chart} (w : Nat) (bounded : w < {radix**7}) :\n"
        source += f"    ∃ h, checkHint .{chart} w h = true := by\n"
        source += dispatch(groups[chart], "  ") + "\n"
    source += """theorem covers (c : Shape) (w : Nat) (bounded : w < radix c ^ 7)
    (available : active c w = true) (mirror : Mirrors c w) :
    ∃ i g, «matches» c w i g = true := by
  obtain ⟨h,ok⟩ : ∃ h, checkHint c w h = true := by
    cases c with
    | hex => exact covers_hex w bounded
    | hept => exact covers_hept w bounded
  exact classified c w h available mirror ok
end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.covers
"""
    (args.output / "CappedAxisCoverage.lean").write_text(source)
    print(json.dumps({chart: len(group) for chart, group in groups.items()}))


if __name__ == "__main__":
    main()
