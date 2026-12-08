"""Verify the original circle rows and their 112 additional strict coarse supports."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path("evidence/research/math-fleet/workers/w160/vega16")
OUT = Path("result")
CIRCLE = ROOT / "circular"
TEN = ROOT / "ten/registered-supports-920/all-induced-homomorphisms"
def main():
    circle = json.loads((CIRCLE / "support-extension.json").read_bytes())["maximalHomomorphisms"]
    packet = json.loads((TEN / "certificate.json").read_bytes())
    basemasks = [v["mask"] for v in packet["positive"]]
    source = (CIRCLE / "CircleTable.lean").read_text()
    packed = re.search(r"def rows : List ℕ := \[([0-9, ]+)\]", source)[1]
    original = [int(x) for x in packed.split(",")]
    assert len(original) == len(circle) == 8 and len(basemasks) == 119
    windows = [tuple((i+j)%11 for j in range(4)) for i in range(11)]
    defined = (CIRCLE / "CircleFold.lean").read_text().split("private def windowSet",1)[1].split("private theorem win_indep",1)[0]
    actual = [tuple(map(int, group.split(","))) for group in re.findall(r"\{([0-9,]+)\}", defined)]
    assert actual == windows
    weights = re.search(r"def window \(w : Weight\) : Weight := !\[(.*?)\]", (CIRCLE/"Andrasfai.lean").read_text())[1]
    assert [tuple(map(int, re.findall(r"w (\d+)", term))) for term in weights.split(",")] == windows
    edges = {(i,j) for i in range(11) for j in range(i+1,11) if 4 <= (j-i)%11 <= 7}
    assert len(edges) == 22 and all((min(i,j),max(i,j)) not in edges for w in windows for i in w for j in w)
    polynomial = re.search(r"def energy \(w : Weight\) : ℝ := 2 \* \((.*?)\)\n", (CIRCLE/"Andrasfai.lean").read_text())[1]
    terms = [(int(i),int(j)) for i,j in re.findall(r"\(w (\d+)\) \* \(w (\d+)\)",polynomial)]
    assert len(terms) == len(edges) and set(terms) == edges
    confirmed = 0
    for (row, stored) in zip(circle,original,strict=True):
        mask, colors = row["mask"],row["phi"]
        assert len(colors) == 16 and all(0 <= x < 11 for x in colors)
        assert stored == mask + sum(v << (16+4*i) for i,v in enumerate(colors))
        for i,j in packet["sourceEdges"]:
            if mask & (1<<i) and mask & (1<<j):
                assert tuple(sorted((colors[i],colors[j]))) in edges
                confirmed += 1
    additional = []
    circle_total = 0
    circle_coarse = 0
    for m in range(65536):
        if not any(m & row["mask"] == m for row in circle):
            continue
        circle_total += 1
        if m&255 and all(m&q for q in (0x300,0x1800,0x4200,0x9000)):
            circle_coarse += 1
            if not any(m & mask == m for mask in basemasks):
                additional.append(m)
    assert (circle_total,circle_coarse,confirmed,len(additional)) == (51968,16575,250,112)
    result = dict(ten_maps=len(basemasks),circle_maps=len(circle),window_checks=len(windows),unordered_energy_terms=len(edges),
                  checked_undirected_images=confirmed,all_circle_supports=circle_total,coarse_circle_supports=circle_coarse,
                  additional=len(additional),additional_masks=additional,coarse_union=24733+len(additional),
                  remaining_coarse=25500-24733-len(additional))
    OUT.mkdir(exist_ok=True)
    (OUT/"andrasfai-census.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="additional_masks"}))


if __name__ == "__main__":
    main()
