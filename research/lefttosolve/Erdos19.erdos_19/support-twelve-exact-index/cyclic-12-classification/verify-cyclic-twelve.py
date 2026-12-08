"""Verify cyclic twelve-color witnesses and the exact finite exclusion list."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys

base=Path(__file__).resolve().parent
def objects(folder):
    for f in sorted(folder.glob('twelve-*.jsonl')):
        for line in f.read_text().splitlines():
            yield json.loads(line)[0]

def check(large,labels,colors):
    assert sorted(labels)==list(range(13)) and labels[12]==0
    assert len(colors)==len(large)
    bins=[0]*13
    for m,c in zip(large,colors):
        assert 1<=c<=12 and not(m&bins[c])
        bins[c]|=m
    for i,j in combinations(range(13),2):
        p=(1<<i)|(1<<j)
        if any(m&p==p for m in large): continue
        c=(labels[i]+labels[j])%13
        assert c!=0 and not p&bins[c]
        bins[c]|=p

if __name__=='__main__':
    source=Path(sys.argv[1])
    allRows=list(objects(source))
    assert len(allRows)==8931
    yes={};no={}
    for f in sorted(base.glob('cyclic12-*.jsonl')):
        for line in f.read_text().splitlines():
            i,permutation,word=json.loads(line)
            assert i not in yes
            labels=[int(c,16) for c in permutation]
            colors=[int(c,16) for c in word]
            check(allRows[i],labels,colors)
            yes[i]=1
    counts=Counter()
    for v in json.loads((base/'exclusions.json').read_text()):
        i=v['index']
        assert i not in no and i not in yes and v['masks']==allRows[i]
        assert v['normalizedRelabelings']==3840*v['shadowMatchings']
        no[i]=1
        counts[len(allRows[i]),'empty shadow' if v['shadowMatchings']==0 else 'positive shadow']+=1
    assert len(yes)==8870 and len(no)==61
    print(len(yes),'verified colorings,',len(no),'exclusions recorded,',dict(sorted(counts.items())))
