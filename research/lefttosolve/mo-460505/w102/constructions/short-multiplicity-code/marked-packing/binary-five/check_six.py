"""Independent full closure of all six-point seeds up to translation."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import hashlib
import json
import numpy as np

here=Path(__file__).resolve().parent
def blocks(rows):
    return sorted({tuple(sorted(z^x for z in [0,*D])) for x in range(32) for D in rows})
def mask(s):return sum(1<<u for u in s)
def vals(mask):return [x for x in range(32) if (mask>>x)&1]
def main():
    data=json.loads((here/'binary-partial-spreads.json').read_bytes())
    seeds=np.array([1|mask(t) for t in combinations(range(1,32),5)],np.uint32)
    assert len(seeds)==169911
    report=[]
    for cl in data['GL_classes']:
        B=blocks(cl['binary_lines']); assert len(B)==72
        assert len({p for b in B for p in combinations(b,2)})==432
        assert set(Counter(x for b in B for x in b).values())=={9}
        masks=[np.uint32(mask(b)) for b in B]
        reached=seeds.copy(); rounds=0
        while True:
            outside=~reached;gain=np.zeros_like(reached)
            for b in masks:
                rem=outside&b
                gain|=np.where((rem&(rem-np.uint32(1)))==0,rem,np.uint32(0))
            if not np.any(gain):break
            reached|=gain; rounds+=1
        score=np.zeros_like(reached,dtype=np.uint8)
        for b in masks:score+=(reached&b)==b
        k=int(score.argmax()); v=int(score[k]); root=vals(int(seeds[k]))
        sub=set(root); steps=[]
        while True:
            size=len(sub)
            for i,b in enumerate(B):
                add=set(b)-sub
                if len(add)==1:
                    x=add.pop();sub.add(x);steps.append([i,x])
            if size==len(sub):break
        contained=[i for i,b in enumerate(B) if set(b)<=sub]
        assert len(contained)==v and mask(sub)==reached[k]
        report.append({'class':cl['id'],'max_captured_hosts':v,'six_seeds_attaining_max_containing_zero':int((score==v).sum()),
             'Synchronous_rounds':rounds,'seed':root,'closure_steps':steps,'contained_blocks':contained,
             'distribution':{int(a):int(b) for a,b in zip(*np.unique(score,return_counts=True))},
             'complete_scores_sha256':hashlib.sha256(score.tobytes()).hexdigest()})
    (here/'six-seed-census.json').write_text(json.dumps({'ordering':'0 followed by lexicographic five-subset of {1,...,31}','per_class_seeds':len(seeds),'cases':report},indent=2)+'\n')
    print([(r['max_captured_hosts'],r['six_seeds_attaining_max_containing_zero']) for r in report])
if __name__=='__main__': main()
