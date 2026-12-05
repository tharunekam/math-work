"""Split the exact six-root profile rows into balanced contiguous checker ranges."""
import argparse
from collections import Counter
import json
import lzma
from pathlib import Path


def plan(folder,shards):
    excluded=set(json.loads((folder/'relaxed-nine-selected.json').read_text())['chosen_ids'])
    roots=[int(r[0]) for r in (line.split() for line in (folder/'models.tsv').read_text().splitlines())
           if int(r[2])==6 and int(r[0]) not in excluded]
    singles=Counter()
    with lzma.open(folder/'reduced-sp.tsv.xz','rt') as src:
        for line in src:
            if line.startswith('S '):singles[int(line.split()[1])]+=1
    if not (1<=shards<=len(roots)):raise ValueError('invalid shard count')
    def cost(r):return 1+4*singles[r]
    total=sum(map(cost,roots));done=0;pos=0;out=[]
    for n in range(shards):
        start=pos;before=done
        while pos<len(roots)-(shards-n-1):
            if pos>start and done*shards>=total*(n+1):break
            done+=cost(roots[pos]);pos+=1
        out.append(dict(index=n,first=roots[start],last=roots[pos-1],roots=pos-start,rows=done-before))
    assert pos==len(roots) and sum(r['rows'] for r in out)==688381
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--shards',type=int,default=96)
    p.add_argument('--index',type=int);p.add_argument('--summary',action='store_true')
    args=p.parse_args();rows=plan(Path(__file__).resolve().parent,args.shards)
    if args.summary:
        print('roots:',sum(r['roots'] for r in rows),'row equations:',sum(r['rows'] for r in rows))
        print('row equations per shard:',min(r['rows'] for r in rows),max(r['rows'] for r in rows))
    elif args.index is None:print(json.dumps(rows,separators=(',',':')))
    else:print(rows[args.index]['first'],rows[args.index]['last'])


if __name__=='__main__':main()
