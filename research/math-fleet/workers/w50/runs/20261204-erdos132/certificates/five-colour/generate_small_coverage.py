"""Generate replayable rooted decision certificates through five sites.

The source catalogue comes from the g7-v1 tables of Alon Amit and Claude.
Every leaf names a model, a site map and a colour permutation. Lean independently
checks these maps on the selected induced subgraph and the entire branching.
"""
import argparse
from functools import lru_cache
from itertools import combinations, permutations
import hashlib
import json
from pathlib import Path
import sys


@lru_cache(maxsize=None)
def pairs(n):
    return tuple(combinations(range(n), 2))


def pack(values, radix):
    result = 0
    for value in reversed(values):
        result = result*radix + value
    return result


def normalize(values):
    labels = {}
    word = tuple(labels.setdefault(v,len(labels)) for v in values)
    return word, labels


def labels_for_pattern(s, word, palette):
    index = {edge:i for i,edge in enumerate(pairs(s))}
    for perm in permutations(range(s)):
        values = [word[index[tuple(sorted((perm[a],perm[b])))]] for a,b in pairs(s)]
        normalized, mapping = normalize(values)
        vertex_map = tuple(perm.index(i) for i in range(s))
        yield normalized,vertex_map,mapping


def coverage_root(n, palette, root, bank, table):
    edges = {pair:colour for pair,colour in zip(pairs(n),root)}
    nodes = [None]
    def visit(addr,prefix):
        size = len(prefix)
        for s in range(2,n+2):
            if (s!=n+1 and s<4) or s>size+1:
                continue
            for chosen in combinations(range(size),s-1):
                augmented = chosen+(n,)
                colours = [prefix[i] if j==n else edges[i,j] for i,j in combinations(augmented,2)]
                normalized,names = normalize(colours)
                model = table.get((s,normalized))
                if model is None:
                    continue
                ident,images,renamed = model
                inverse = {v:k for k,v in names.items()}
                actual = {a:inverse[b] for a,b in renamed.items()}
                available = iter(c for c in range(palette) if c not in actual.values())
                cmap = [actual[c] if c in actual else next(available) for c in range(palette)]
                vmap = [augmented[i] for i in images]
                nodes[addr]=('stop',ident,pack(vmap,16),pack(cmap,8))
                return
        if size == n:
            raise ValueError(('unclassified',n,root,prefix))
        first=len(nodes)
        nodes[addr]=('split',first)
        nodes.extend([None]*palette)
        for c in range(palette):
            visit(first+c,prefix+(c,))
    visit(0,())
    return nodes


def load_shapes(n,k,published):
    sys.path.insert(0,str(published/'seven-distances'))
    from fewdist import all_patterns,canonical
    cert=published/'seven-distances/certificates'
    obstruct = {}
    for line in (cert/'level5.jsonl').read_bytes().splitlines():
        r=json.loads(line)
        if max(r['pattern'])<k:
            obstruct.setdefault(r['n'],[]).append(tuple(r['pattern']))
    def kept(size):
        if size<=4:
            forbidden={canonical(v) for v in obstruct.get(size,[])}
            return [t for t in all_patterns(size,max_colours=k) if t not in forbidden]
        return [tuple(t) for t in json.loads((cert/f'L{size}.json').read_bytes())['patterns'] if max(t)<k]
    parents=kept(n) if n>1 else [()]
    bank=[]
    for s in range(4,n+2):
        bank.extend((s,m,'forbidden') for m in obstruct.get(s,[]))
    bank.extend((n+1,m,'kept') for m in kept(n+1))
    return parents,bank


def emit(n,k,published,out,first=None):
    parents,bank=load_shapes(n,k,published)
    prefix=f'FiveHereditaryK{k}N{n}'
    out.mkdir(exist_ok=True,parents=True)
    data=[{'n':s,'word':list(w),'status':status} for s,w,status in bank]
    (out/(prefix+'.json')).write_text(json.dumps(data,separators=(',',':'))+'\n')
    bankfile = 'module\npublic import HereditaryDecision\npublic section\n'
    bankfile += 'namespace Erdos132.HereditaryColour.'+prefix+'\n'
    bankfile += 'set_option maxRecDepth 20000 in\n@[expose] def bank : Array Shape := #[\n'
    bankfile += ',\n'.join(f'  ⟨{s},{pack(w,k)}⟩' for s,w,_ in bank)+'\n]\n'
    bankfile += 'end Erdos132.HereditaryColour.'+prefix+'\n'
    (out/(prefix+'.lean')).write_text(bankfile)
    look={}
    for idx,(s,word,_) in enumerate(bank):
        for norm,vertex,colours in labels_for_pattern(s,word,k):
            look.setdefault((s,norm),(idx,vertex,colours))
    stat=[]
    for idx,root in enumerate(parents):
        if first is not None and first!=idx:
            continue
        nodes=coverage_root(n,k,root,bank,look)
        name=prefix+'R'+str(idx)
        outsrc='module\npublic import '+prefix+'\npublic section\nnamespace Erdos132.HereditaryColour.'+name+'\n'
        outsrc+='set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n'
        outsrc+='@[expose] def nodes : Array Node := #[\n'
        def encode(x):
            if x[0]=='split':
                return f'  .split {x[1]}'
            return f'  .stop ⟨{x[1]},{x[2]},{x[3]}⟩'
        outsrc+=',\n'.join(map(encode,nodes))+'\n]\n'
        outsrc+=f'@[expose] def root := packed (by decide : 0 < {k}) {n} {pack(root,k)}\n'
        outsrc+=f'theorem covers (r : Row {k}) : Matches (by decide) {prefix}.bank (fullEdge root r) :=\n'
        outsrc+=f'  covered (nodes := nodes) {n} (by decide) r\n'
        outsrc+='end Erdos132.HereditaryColour.'+name+'\n#print axioms Erdos132.HereditaryColour.'+name+'.covers\n'
        (out/(name+'.lean')).write_text(outsrc)
        stat.append({'idx':idx,'root':list(root),'nodes':len(nodes),'leaves':sum(t[0]=='stop' for t in nodes)})
    print(n,k,len(bank),len(look),stat,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,choices=(1,2,3,4))
    p.add_argument('k',type=int,choices=(5,6))
    p.add_argument('published',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--parent',type=int)
    a=p.parse_args()
    emit(a.n,a.k,a.published,a.output,a.parent)
