"""Reconstruct the cyclic edge masks from the 55 point pairs for each vertex order."""
from itertools import combinations
from pathlib import Path
import argparse
import ast
import re


def packed(seq, width):
    return sum(value << (width * index) for index, value in enumerate(seq))


def compact(source, destination):
    text = source.read_text()
    pairs = list(combinations(range(11), 2))
    blocks = list(combinations(range(11), 3))
    pair_ids = {pair: i for i, pair in enumerate(pairs)}
    owners = [(1 << a) | (1 << b) for a, b in pairs]
    block_pairs = [[pair_ids[pair] for pair in combinations(block, 2)] for block in blocks]
    tags = packed([p for row in block_pairs for p in row], 6)
    start = text.index('def base : Nat')
    text = text[:start] + f"""/-- Each triangle indexes three of the 55 unordered pairs of distinct vertices. -/
def trianglePairs : Nat := {hex(tags)}
def pairVertices : Nat := {hex(packed(owners, 11))}

def eventMask (labelWord pairId : Nat) : Nat :=
  ((pairVertices >>> (11*pairId)) &&& 2047) <<< (11*((labelWord >>> (4*pairId)) &&& 15))

def buildEdge (labelWord : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, triples =>
    let a := eventMask labelWord (triples &&& 63)
    let b := eventMask labelWord ((triples >>> 6) &&& 63)
    let c := eventMask labelWord ((triples >>> 12) &&& 63)
    (a ||| b ||| c) ||| (buildEdge labelWord n (triples >>> 18) <<< 121)

""" + text[start:]
    labels = {i: ast.literal_eval(row) for i, row in re.findall(r'^def label(\d+) : List Nat := (\[[^\n]+\])$', text, re.M)}
    def replace(match):
        i, literal = match.groups()
        coloring = [(labels[i][a] + labels[i][b]) % 11 for a, b in pairs]
        block_masks = [
            (owners[a] << (11*coloring[a])) |
            (owners[b] << (11*coloring[b])) | (owners[c] << (11*coloring[c]))
            for a, b, c in block_pairs
        ]
        assert packed(block_masks, 121) == int(literal, 16), i
        return f'def edge{i} : Nat := buildEdge {hex(packed(coloring, 4))} 165 trianglePairs'
    text, count = re.subn(r'^def edge(\d+) : Nat := (0x[a-fA-F0-9]+)$', replace, text, flags=re.M)
    assert count == 30
    for depth in range(14):
        limits = (f'-- M2Palette{depth:02}.lean', f'-- M2Palette{depth+1:02}.lean' if depth < 13 else '-- M2PaletteBind00.lean')
        start = text.index(limits[0])
        end = text.index(limits[1], start+len(limits[0]))
        section = text[start:end]
        rows = re.findall(r'^def words\d+_\d+ : List Nat := (\[[^\n]+\])', section, re.M)
        words = [word for row in rows for word in ast.literal_eval(row)]
        assert len(words) == (1,1,2,4,12,31,89,224,439,506,269,38,6,2)[depth]
        nums = ','.join(hex(w) for w in words)
        body = f'''{limits[0]}
namespace E19MatchTwo.Palette
def words{depth:02} : List Nat := [{nums}]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept{depth:02} : words{depth:02}.all (check {depth}) = true := by decide +kernel
end E19MatchTwo.Palette

'''
        text = text[:start] + body + text[end:]
    destination.write_text(text)
    print(f'{count} edge masks reproduced, 1624 witnesses packaged; {destination.stat().st_size} bytes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    compact(args.source,args.destination)
