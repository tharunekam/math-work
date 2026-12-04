"""Compare every archived cap rejection and reachable frontier using symbolic row images."""
import base64
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time
import zlib
from row_mdd import Relation
def varint(value):
    assert value >= 0
    encoded = bytearray()
    while value >= 128:
        encoded.append(128 | (value & 127))
        value >>= 7
    encoded.append(value)
    return encoded

def hashes(raw):return hashlib.sha256(raw).hexdigest()
def windows(paths):
    masks=[]
    for n,wanted in zip(paths,("2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662","af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754")):
        b=n.read_bytes();assert hashes(b)==wanted
        masks.extend(json.loads(b))
    hit=[0]*256
    for i,rows in enumerate(masks):
        for r,c in rows:hit[16*r+c]|=1<<i
    full=(1<<len(masks))-1;pairs=[];triples=[]
    for i,j in itertools.combinations(range(256),2):
        missing=full&~(hit[i]|hit[j])
        if not missing:pairs.append((i,j))
        for k in range(j+1,256):
            if hit[k]&missing==missing:triples.append((i,j,k))
    assert len(pairs)==4 and len(triples)==3372
    def cov(ids,flip):return [(i//16,32-i%16 if flip else i%16) for i in ids]
    f4=[cov(a,False)+cov(b,True) for a,b in itertools.product(pairs,repeat=2)]
    f5=[x+[(r,16)] for x in f4 for r in range(16)]
    f5.extend(cov(a,False)+cov(b,True) for a,b in itertools.product(pairs,triples))
    return f4,f5

def solve(d,sequence,old,fail,h):
    keep=[]
    for idx in old:
        desired=[(1<<h)-1]*33
        for r,c in sequence[idx]:
            if r<h:desired[c]&=~(1<<r)
        state=d.zero
        for j,t in enumerate(desired):
            state=d.step(state,t,j>=31)
            if state==0:break
        if state:
            assert state==d.zero;keep.append(idx)
        else:fail[idx]=h
    return keep

def packet(d):
    # Concrete finite sets are represented by full child tuples, not by hashes.
    # A nonempty node's level is one plus that of any non-rejecting child.
    retained=d.retained();ids={0:0,1:1};rows=bytearray(varint(len(retained)))
    for i in retained:
        kids=d.nodes[i];flag=sum((1<<j) for j,x in enumerate(kids) if x)
        assert flag
        rows.append(flag)
        for c in kids:
            if c:rows.extend(varint(ids[c]))
        ids[i]=len(ids)
    roots={i:ids[i] for i in d.frontier_ids}
    transitions=bytearray(varint(len(d.frontier_caches)))
    for (src,target,tail),dest in sorted(d.frontier_caches.items()):
        for v in (roots[src],2*target+int(tail),roots[dest]):transitions.extend(varint(v))
    return bytes(rows),bytes(transitions)

def run():
    start=time.monotonic()
    archive,old,lift,out=map(Path,sys.argv[1:])
    source=json.loads(archive.read_bytes())
    seq4,seq5=windows([old,lift]);f4=[17]*len(seq4);f5=[17]*len(seq5)
    s4=list(range(len(seq4)));s5=list(range(len(seq5)));hists=[]
    d=Relation(1)
    for h,record in enumerate(source['history'],1):
        d.h=h;d.zero=1
        for rem in range(1,h+3):d.zero=d.mk(rem,(d.zero,0,0,0))
        d.frontier_ids.add(d.zero)
        prior=(len(d.unique),len(d.union_cache),len(d.post_cache))
        s4=solve(d,seq4,s4,f4,h);s5=solve(d,seq5,s5,f5,h)
        assert len(s4)==record.get('at_most_four',{}).get('remaining',0)
        assert len(s5)==record['five']['remaining']
        hists.append(dict(height=h,four=len(s4),five=len(s5),new_nodes=len(d.unique)-prior[0],
                          new_unions=len(d.union_cache)-prior[1],new_images=len(d.post_cache)-prior[2]))
    assert bytes(f4)==zlib.decompress(base64.b64decode(source['four_first_rejected']))
    assert bytes(f5)==zlib.decompress(base64.b64decode(source['five_first_rejected']))
    for a,q in zip(source['direct'],s5):
        assert [list(p) for p in seq5[q]]==a['holes']
        seq=d.sequence(seq5[q]);assert list(map(d.count,seq))==a['forward_counts']
    nodes,ed=packet(d)
    def wire(data):return dict(raw_bytes=len(data),deflate9_bytes=len(zlib.compress(data,9)),sha256=hashes(data))
    report=dict(coverage='all 16 four-hole and 13,744 five-hole candidates at every recorded height; 204 forward counts of final six',
        source_result_sha256=hashes(archive.read_bytes()),four=len(s4),five=len(s5),
        elimination4_sha256=hashes(bytes(f4)),elimination5_sha256=hashes(bytes(f5)),
        total_interior_anchor_groups=sum(x['five']['groups'] for x in source['history']),
        maximum_archive_frontier=max(x['five']['peak'] for x in source['history']),
        rows=wire(nodes),transition_records=wire(ed),both=wire(nodes+ed),wall_seconds=time.monotonic()-start,
        history=hists,**d.stats())
    (out/'row-mdd-caps.json').write_text(json.dumps(report,indent=2)+'\n')
    (out/'row-mdd-registered-nodes.bin').write_bytes(nodes)
    (out/'row-mdd-registered-steps.bin').write_bytes(ed)
    print(json.dumps({k:v for k,v in report.items() if k!='history'},indent=2))
if __name__=='__main__':run()
