"""Check complete pair/large coloring witnesses by direct line intersections."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, zip_longest
from pathlib import Path
import json
import sys

folder = Path(__file__).resolve().parent
inputs = [Path(s) for s in sys.argv[1:4]]
if len(inputs) != 3:
    raise SystemExit("usage: python3 verify-cyclic.py MODEL_MASKS.csv OUTPUT.txt MENU.txt")
geometries, assignments, menu_file = inputs
menus = [tuple(map(int,line.split())) for line in menu_file.read_text().splitlines()]
for menu in menus:
    assert sorted(menu)==list(range(13))
pair_masks = [(x,y,(1<<x)|(1<<y)) for x,y in combinations(range(13),2)]
trials = Counter()
line_count=0
hasher=sha256()
with geometries.open() as physical, assignments.open() as witnesses:
    for index, (geometry,witness) in enumerate(zip_longest(physical,witnesses)):
        assert geometry is not None and witness is not None
        blocks=tuple(map(int,geometry.strip().split(',')))
        fields=tuple(map(int,witness.split()))
        assert fields[0]==index and len(fields)==15+len(blocks)
        attempt=fields[1]
        label=fields[2:15]
        assert label==menus[attempt-1]
        big_colors=fields[15:]
        groups=[0]*13
        pair_seen=set()
        for b,c in zip(blocks,big_colors):
            assert 0<=c<13 and b>>13==0 and b.bit_count()>=3 and groups[c]&b==0
            groups[c] |= b
            for i,j in combinations([i for i in range(13) if b>>i&1],2):
                assert (i,j) not in pair_seen
                pair_seen.add((i,j))
            line_count+=1
        for i,j,mask in pair_masks:
            if (i,j) not in pair_seen:
                c=(label[i]+label[j])%13
                assert not (mask & groups[c])
                groups[c]|=mask
                line_count+=1
        trials[attempt]+=1
        hasher.update(bytes([attempt,*big_colors]))
print(json.dumps({'geometries':sum(trials.values()),'linesChecked':line_count,'maximumPermutationIndex':max(trials),
    'trialCounts':dict(sorted(trials.items())),'compactWitnessSHA256':hasher.hexdigest(),
    'modelSHA256':sha256(geometries.read_bytes()).hexdigest(),'menuSHA256':sha256(menu_file.read_bytes()).hexdigest()}))
