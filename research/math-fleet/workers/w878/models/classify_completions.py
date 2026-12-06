"""Decode the rooted double-tree search output and certify each completed labeled incidence matrix."""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path

from find_witness import extend
from model_witness import ORDER, check_witness, graph, incidence_matrix, load_registered, model_rows

LABELS = [20,59,60,*range(16,20),*range(51,59),*range(16),
          61,21,22,*range(62,66),*range(23,31),*range(35,51),
          *range(31,35),*range(66,70)]
assert sorted(LABELS)==list(range(70))


def decode(record):
    parts = record.strip().split()
    mask = int(parts[0])
    pa, pb = ([int(c,16) for c in v] for v in parts[1:3])
    if not 0 <= mask < 2**16 or len(pa) != 16 or len(pb) != 16:
        raise ValueError("Bit field outside its registered range")
    rows = [set() for _ in range(ORDER)]

    def add(v,w):
        p,l = sorted((LABELS[v],LABELS[w]))
        if p >= ORDER or l < ORDER or l-ORDER in rows[p]:
            raise ValueError("Repeated edge or endpoints in the same bipartition")
        rows[p].add(l-ORDER)

    add(0,31)
    for i in range(1,31):
        add((i-1)//2,i)
        add(31+(i-1)//2,31+i)
    for i in range(4):
        for j in range(4):
            if mask & (1<<(4*i+j)):
                add(62+i,66+j)
    for j in range(16):
        for i in range(4):
            if pa[j] & (1<<i):
                add(62+i,46+j)
            if pb[j] & (1<<i):
                add(15+j,66+i)
    for word in parts[3:]:
        v,w = (int(x) for x in word.split(','))
        if not (0<=v<16 and 0<=w<16):
            raise ValueError("Invalid leaf index")
        add(15+v,46+w)
    if not all(len(g)==3 for g in graph(rows)):
        raise ValueError("The completed graph is not cubic")
    return rows


def rooted_graph_colors(g, row, col, flipped):
    colors = [int(flipped)]*ORDER+[int(not flipped)]*ORDER
    colors[row if not flipped else col],colors[col if not flipped else row]=2,3
    for _ in range(len(g)):
        keys = [(colors[v],*sorted(colors[w] for w in ns)) for v,ns in enumerate(g)]
        sig = tuple(sorted(Counter(keys).items()))
        labels={key:i for i,(key,_) in enumerate(sig)}
        next_colors=[labels[k] for k in keys]
        if len(labels)==len(set(colors)):
            return sig,next_colors
        colors=next_colors
    raise AssertionError("Finite refinement did not stabilize")


class ModelIndex:
    def __init__(self,models):
        self.models=models
        self.index=defaultdict(list)
        for model in models:
            g=graph(model_rows(model))
            for r in range(ORDER):
                for c in g[r]:
                    for flip in (False,True):
                        sig,colors=rooted_graph_colors(g,r,c,flip)
                        known = self.index[sig]
                        duplicate = False
                        for t, orientation, representative_graph, representative_colors in known:
                            if t != model['t'] or orientation != flip:
                                continue
                            mapping = extend(g, representative_graph, colors, representative_colors)
                            if mapping is not None and all(
                                    mapping[b] in representative_graph[mapping[a]]
                                    for a, ns in enumerate(g) for b in ns):
                                duplicate = True
                                break
                        if not duplicate:
                            known.append((model['t'],flip,g,colors))

    def witness(self,rows):
        g=graph(rows)
        if 61 not in g[20]:
            raise ValueError("The distinguished tree edge is required")
        sig,colors=rooted_graph_colors(g,20,61,False)
        R=incidence_matrix(rows)
        for t,flip,model,old_colors in self.index.get(sig,[]):
            m=extend(model,g,old_colors,colors)
            if m is None:
                continue
            p,l=(m[ORDER:],m[:ORDER]) if flip else (m[:ORDER],m[ORDER:])
            w={'t':t,'flip':flip,'p':p,'l':[y-ORDER for y in l]}
            if not check_witness(R,w,self.models):
                raise AssertionError("The proposed model witness is invalid")
            return w
        return None


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered',type=Path)
    parser.add_argument('solutions',type=Path)
    parser.add_argument('witnesses',type=Path)
    args=parser.parse_args()
    idx=ModelIndex(load_registered(args.registered))
    counts=Counter()
    packed=hashlib.sha256()
    opened=gzip.open if args.solutions.suffix=='.gz' else open
    with opened(args.solutions,'rt') as f,gzip.open(args.witnesses,'wt') as w:
        for pos,line in enumerate(f,1):
            packed.update(line.encode())
            rows=decode(line);result=idx.witness(rows)
            if result is None:
                raise ValueError(f"Unmatched completion line {pos} ({line.rstrip()})")
            counts[result['t']]+=1
            w.write(json.dumps(result,separators=(',',':'))+'\n')
    report={'decoded_solutions':sum(counts.values()),'by_model':dict(sorted(counts.items())),
            'solution_text_sha256':packed.hexdigest(),'certificate':'one checked model-to-input isomorphism per line'}
    print(json.dumps(report,sort_keys=True))

if __name__=='__main__':
    main()
