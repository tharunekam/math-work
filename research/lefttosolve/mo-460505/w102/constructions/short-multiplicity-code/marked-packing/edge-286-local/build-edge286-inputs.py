"""Build both encodings of each K5/Petersen local template."""
import json
from collections import deque
from pathlib import Path


def build_blocks(vertices, edges, light_edges, same_spare):
    blocks = [list(pair) for pair in vertices]
    for offset, edge in enumerate(light_edges):
        for block in edges[edge]:
            blocks[block].append(5 + offset)
    next_spare = 14
    for block in blocks:
        while len(block) < 4:
            block.append(14 if same_spare else next_spare)
            next_spare += 1
        assert len(set(block)) == 4
    return blocks


def forest_form(blocks):
    vertices = sorted({v for row in blocks for v in row[2:]})
    seen, used, roots, sequence = set(), set(), [], []
    for start in vertices:
        if start in seen:
            continue
        roots.append(start)
        seen.add(start)
        work = deque([start])
        while work:
            here = work.popleft()
            for index, (h, j, a, b) in enumerate(blocks):
                if index in used or here not in (a,b):
                    continue
                after = b if a == here else a
                if after not in seen:
                    sequence.append([index,h,j,here,after,0])
                    seen.add(after)
                    used.add(index)
                    work.append(after)
    for index, (h,j,a,b) in enumerate(blocks):
        if index not in used:
            sequence.append([index,h,j,a,b,1])
    seen_high = set()
    for row in sequence:
        for high in row[1:3]:
            row.append(int(high in seen_high))
            seen_high.add(high)
    return roots, sequence


def main():
    doc = json.loads(Path("petersen-light-matchings.json").read_text())
    with open("native-286-templates.txt","w") as native, open("unlabeled-286-blocks.txt","w") as unchanged:
        for orbit, record in enumerate(doc["orbits"]):
            for same in range(2 if record["common_medium"] else 1):
                B=build_blocks(doc["vertices"],doc["edges"],record["indices"],same)
                r,s=forest_form(B)
                print(orbit,same,len(r),*r,file=native)
                for line in s:
                    print(*line,file=native)
                print(orbit,same,1+max(max(b) for b in B),file=unchanged)
                for line in B:
                    print(*line,file=unchanged)


if __name__=="__main__":
    main()
