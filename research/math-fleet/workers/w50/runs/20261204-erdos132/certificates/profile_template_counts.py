"""Measure reuse of old-edge hypotheses across the complete profile certificates."""
import argparse
import json
import lzma
import struct
from collections import Counter
from itertools import combinations
from pathlib import Path

import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('words', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--unique',type=Path)
    args = parser.parse_args()
    old_pairs = {pair:i for i,pair in enumerate(combinations(range(6),2))}
    # The stream contains little-endian (root,stage,size) triples, followed
    # by size witness words. Sorting locally separates repeated placements.
    if args.unique:
        words = np.load(args.unique,mmap_mode='r')
    else:
        groups = []
        with lzma.open(args.words,'rb') as data:
            while head := data.read(24):
                _,_,n = struct.unpack('<QQQ',head)
                raw = data.read(n*8)
                if len(raw) != n*8: raise ValueError('truncated geometric words')
                groups.append(np.frombuffer(raw,dtype='<u8'))
        words = np.unique(np.concatenate(groups))
        del groups
    ids = (words & 65535).astype(np.uint16)
    models = [s.split() for s in (Path(__file__).resolve().parent/'models.tsv').read_text().splitlines()]
    prefixes = []
    stages = Counter()
    for mid in np.unique(ids):
        batch = words[ids==mid]
        _,_,n,edges = models[int(mid)]
        n = int(n)
        sites = [(batch >> (16+4*i)) & 15 for i in range(n)]
        colors = [(batch >> (52+2*c)) & 3 for c in range(4)]
        old = np.zeros(len(batch),dtype=np.uint64)
        stage = (np.maximum.reduce(sites)-5)
        for c,(i,j) in zip(edges,combinations(range(n),2),strict=True):
            a = np.minimum(sites[i],sites[j]); b = np.maximum(sites[i],sites[j])
            for (u,v),e in old_pairs.items():
                select = (a==u) & (b==v)
                old[select] |= (colors[int(c)][select]+1) << (3*e)
        if not np.all((stage==1)|(stage==2)): raise ValueError('bad added site')
        for s in (1,2): stages[s] += int(np.sum(stage==s))
        prefixes.append(np.unique(old|(stage<<45)))
    old_keys = np.unique(np.concatenate(prefixes)); summary = {
        'unique_words':len(words),'words_by_stage':dict(stages),
        'old_edge_hypotheses_by_stage':{s:int(np.sum((old_keys>>45)==s)) for s in (1,2)},
    }
    args.output.write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)


if __name__ == '__main__': main()
