"""Delete representative rows whose successors admit already refuted subgraphs."""
import argparse
import json
from pathlib import Path
import random


def optimize(packet, witnesses):
    nodes = packet['nodes']
    embeds = [[] for _ in nodes]
    for name, f in witnesses.items():
        smaller, larger = map(int,name.split(','))
        g = nodes[smaller]['rows']; big = nodes[larger]['rows']
        assert len(f) == len(g) == len(set(f)) and all(0<=v<len(big) for v in f)
        assert all(not ((r>>v)&1) or (big[f[j]]>>(f[v]))&1 for j,r in enumerate(g) for v in range(len(g)))
        embeds[larger].append(smaller)
    options=[[(x[1], sum(1<<i for i in embeds[x[1]])) for x in n['extensions'] if x[1] is not None] for n in nodes]
    possibilities=[sorted({msk for _,msk in n}) for n in options]
    cost=[len(n['extensions'])+1 for n in nodes]
    def closure(allow,witness=False):
        used=0
        table={}
        while True:
            gain=0
            for j in allow:
                if (used>>j)&1: continue
                if all(xs&used for xs in possibilities[j]):
                    gain |= 1<<j
                    if witness:
                        table[j]={dest:min([p for p in embeds[dest] if (used>>p)&1], key=lambda p:cost[p]) for dest,_ in options[j]}
            if gain == 0 or gain&1:
                return table if witness and gain&1 else bool(gain&1)
            used |= gain
    rng=random.Random(141)
    best=None
    for it in range(400):
        all_nodes=list(range(len(nodes)))
        if it: rng.shuffle(all_nodes)
        else: all_nodes.sort(key=lambda j:-cost[j])
        enabled=set(all_nodes)
        for i in all_nodes:
            if i != 0 and closure(enabled-{i}):
                enabled.remove(i)
        score=sum(cost[j] for j in enabled),len(enabled)
        if best is None or score<best[0]:
            best=score,enabled
    score,enabled=best
    proof=closure(enabled,True)
    reach=set()
    def walk(i):
        if i in reach: return
        reach.add(i)
        for j in proof[i].values(): walk(j)
    walk(0)
    out={}
    for i,targets in proof.items():
        if i not in reach: continue
        out[i]={d:{'row':p,'map':witnesses[f'{p},{d}']} for d,p in targets.items()}
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['certificate','embeddings','out']:
        p.add_argument(arg,type=Path)
    a=p.parse_args()
    packet=json.loads(a.certificate.read_text())
    result=optimize(packet,json.loads(a.embeddings.read_text()))
    print('New representative count:', len(result), 'covered choices:',sum(len(packet['nodes'][i]['extensions']) for i in result))
    a.out.write_text(json.dumps(result,separators=(',',':')))
