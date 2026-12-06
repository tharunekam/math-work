"""Compare two exact enumerators and directly check every returned orientation."""
import argparse
from collections import Counter
import csv
import hashlib
from itertools import combinations
import json
from pathlib import Path

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('roster',type=Path)
    parser.add_argument('directory',type=Path)
    args=parser.parse_args()
    root=args.directory
    words=args.roster.read_text().splitlines()
    line_count=len(words)
    triples=list(combinations(range(13),3))
    assert len(set(words))==line_count==1461
    row_files=[root/'conflict-rows.tsv',root/'second-rows.tsv']
    count_files=[root/'conflict-counts.tsv',root/'second-counts.tsv']
    load=lambda p:[tuple(map(int,t.split())) for t in p.read_text().splitlines()]
    full,other=[load(p) for p in row_files]
    assert sorted(full)==sorted(other) and len(set(full))==len(full)
    by_skeleton=Counter()
    for word in words:
        assert set(word)<={'0','1'} and len(word)==len(triples) and word.count('1')==173
        faces={t for t,b in zip(triples,word,strict=True) if b=='1'}
        assert all(any(t not in faces for t in combinations(Q,3)) for Q in combinations(range(13),4))
    profiles=Counter()
    for ix,*r in full:
        assert len(r)==13 and 0<=ix<line_count
        arc=lambda i,j: r[i]>>j&1
        assert all(0<=row<1<<13 and not arc(i,i) for i,row in enumerate(r))
        assert all(not(arc(i,j) and arc(j,i)) for i,j in combinations(range(13),2))
        h=0
        for t,b in zip(triples,words[ix],strict=True):
            i,j,k=t
            fork=bool((arc(i,j) and arc(i,k))or(arc(j,i) and arc(j,k))or(arc(k,i) and arc(k,j)))
            assert not(fork and b=='1')
            h+=(not fork and b=='0')
        assert h<=16
        assert 113-h==sum(row.bit_count()*(row.bit_count()-1)//2 for row in r)
        profiles[h,sum(row.bit_count() for row in r)]+=1
        by_skeleton[ix]+=1
    nodes=[]
    for path in count_files:
        table=list(csv.DictReader(path.read_text().splitlines(),delimiter='\t'))
        assert len(table)==line_count
        assert all(int(d['orientations'])==by_skeleton[i]>0 and int(d['class'])==i for i,d in enumerate(table))
        nodes.append(sum(int(d['nodes']) for d in table))
    digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    print(json.dumps(dict(ordinary_types=line_count,unique_assignments=len(full),fork_threshold=97,
       inputs_sha256={p.name:digest(p) for p in [args.roster,*row_files,*count_files]},
       nodes_by_search=dict(zip(['conflict_partition','row_domains'],nodes)),max_per_type=max(by_skeleton.values()),
       hole_arc_histogram={f'h{h}_a{a}':z for (h,a),z in sorted(profiles.items())}),indent=2))
if __name__=='__main__':main()
