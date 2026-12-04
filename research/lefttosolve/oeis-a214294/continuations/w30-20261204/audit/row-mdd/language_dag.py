"""Encode overhang unions after forgetting the positions of upper holes."""
from pathlib import Path
from row_mdd import Relation
from certify_caps import packet
import sys,json,zlib,hashlib
def build(d,words,remaining):
    if not words:return 0
    if not remaining:return 1
    sets=[set() for _ in range(4)]
    for x in words:sets[x%4].add(x//4)
    return d.mk(remaining,tuple(build(d,s,remaining-1) for s in sets))
def main():
    output=Path(sys.argv[1]);d=Relation(1);d.frontier_ids={0};receipts=[]
    for p in map(Path,sys.argv[2:]):
        raw=p.read_bytes()
        a=json.loads(zlib.decompress(raw) if p.name.endswith('zlib') else raw)
        words={int(s,16) for profile in a for s in profile['masks']}
        # Read lower two-row labels from left to right, interleaving bit planes.
        serialized={sum(((x>>c&1)+2*(x>>(33+c)&1))<<(2*c) for c in range(33)) for x in words}
        root=build(d,serialized,33);d.frontier_ids.add(root)
        only={root};seen=set()
        while only:
            n=only.pop()
            if n>1 and n not in seen:
                seen.add(n);only.update(d.nodes[n])
        receipts.append(dict(input=p.name,labels=len(words),root=root,reachable_nodes=len(seen)))
    nodes,_=packet(d)
    j=dict(stages=receipts,all_nodes=len(d.retained()),bytes=len(nodes),deflated=len(zlib.compress(nodes,9)),
           sha256=hashlib.sha256(nodes).hexdigest())
    print(json.dumps(j));output.write_text(json.dumps(j,indent=2)+'\n')
if __name__=='__main__':main()
