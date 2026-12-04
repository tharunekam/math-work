"""Use exact symbolic bridge tilings on a signed Q partial warmed by authentic packets."""
import argparse,json
from pathlib import Path
from types import SimpleNamespace
import q7_long_search as q
import bridge_neighborhood as tiles

def main(a):
    q.PACKET=q.Packet(Path(a.packet));p=q.PACKET
    tiles.full_slots=p.slots;tiles.blocked=lambda c,es,sink:p.cyclecuts(c,set(es))
    tiles.verify=q.verify;tiles.strand_map=p.walk
    seeds=[];seen=set()
    for f in a.files:
        for line in Path(f).read_text().splitlines():
            d=json.loads(line);C=d['C']
            if C>a.C or (a.C-C)%p.p:continue
            es=set(map(tuple,d['edges']))
            es.update((C+j*p.p-x,C+j*p.p-y)for j in range((a.C-C)//p.p) for x,y in p.edges)
            old=q.validate_partial(a.C,es)
            assert len(old)==d['remaining']
            if frozenset(es)in seen:continue
            seen.add(frozenset(es));seeds.append({'C':a.C,'remaining':len(old),'edges':sorted(es)})
    seeds.sort(key=lambda d:d['remaining']);seeds=seeds[:8]
    if not seeds:raise ValueError('no matching Q seed phase')
    fp=Path(a.out).with_suffix('.initial.jsonl');fp.write_text(''.join(json.dumps(k)+'\n'for k in seeds))
    tiles.search(SimpleNamespace(files=[fp],C=a.C,K=a.K,seed=a.seed,seconds=a.seconds,local=a.local,out=a.out))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--packet',required=True);p.add_argument('--C',type=int,required=True);p.add_argument('--K',type=int,default=30);p.add_argument('--seconds',type=float,default=150);p.add_argument('--local',type=float,default=.12);p.add_argument('--seed',type=int,default=711);p.add_argument('--out',required=True);main(p.parse_args())
