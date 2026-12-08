"""Generate compact Lean kernel pages and the exhaustive seven-digit coverage theorem."""

import argparse
import json
import sys
from pathlib import Path

WITNESSES = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(WITNESSES))
from circular_hints import classify

CHUNK = 64
PAGE = 512
SHAPES = (("hex", "H", 4), ("hept", "P", 5))


def checked_sources(output, chart, letter, radix, hints):
    assert len(hints) == radix**7
    blocks = []
    for start in range(0, len(hints), PAGE):
        chunk = hints[start : start + PAGE]
        assert all(0 <= hint < 2048 for hint in chunk)
        packed = [
            sum(v << (11 * i) for i, v in enumerate(chunk[j : j + CHUNK]))
            for j in range(0, len(chunk), CHUNK)
        ]
        assert chunk == [
            (packed[i // CHUNK] >> (11 * (i % CHUNK))) % 2048
            for i in range(len(chunk))
        ]
        name = f"AxisCoverage{letter}{len(blocks):03d}"
        source = f"""import CappedAxisPages

namespace Erdos132.CappedAxisWords.{name}
set_option maxRecDepth 300000
set_option maxHeartbeats 0

def hints : Array Nat := #[{", ".join(map(hex, packed))}]
theorem checked : page .{chart} {start} {len(chunk)} hints = true := by decide +kernel
end Erdos132.CappedAxisWords.{name}
#print axioms Erdos132.CappedAxisWords.{name}.checked
"""
        (output / f"{name}.lean").write_text(source)
        blocks.append((name, start, len(chunk)))
    return blocks


def dispatch(blocks, indent):
    if len(blocks) == 1:
        name, _, _ = blocks[0]
        return indent + f"exact page_word {name}.hints {name}.checked (by omega) (by omega)\n"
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
