"""Recover a five-hole full cap from a nine-row four/five-hole prefix."""
import json,sys,time,zlib,hashlib
from pathlib import Path
from functools import lru_cache
from row_mdd import Relation
from symbolic_interfaces import interface_language,enumerate_pairs
from certify_caps import packet

def main():
    prefix=int(sys.argv[1]);low,high,known,out=map(Path,sys.argv[2:6]);end=int(sys.argv[6]) if len(sys.argv)>6 else 16;h=end-prefix
    source=[json.loads(zlib.decompress(v.read_bytes())) for v in (low,high)]
    d=Relation(h);outD=Relation(1);initial=time.monotonic()
    @lru_cache(None)
    def allowed_one(zero,one,target,tail):
        n1=d.step(one,target,tail) if one else 0
        n0=d.step(zero,target,tail) if zero else 0
        if zero:
            for r in range(h):
                if target>>r&1:n1=d.union(n1,d.step(zero,target^(1<<r),tail))
        d.frontier_ids.update([n0,n1]);return n0,n1
    def targets(n):return [((1<<h)-1)^((n>>c&1)+2*(n>>(33+c)&1)) for c in range(33)]
    @lru_cache(None)
    def compute(n,budget):
        ts=targets(n);z=d.zero;o=0
        for j,t in enumerate(ts):
            if budget:z,o=allowed_one(z,o,t,j>=31)
            else:z=d.step(z,t,j>=31)
            if not z and not o:return ()
        if not (o if budget else z):return ()
        pre=[(r,c) for r in range(2) for c in range(33) if n>>(33*r+c)&1]
        opts=[(r,c) for c in range(33) for r in range(h) if ts[c]>>r&1] if budget else [None]
        successes=[]
        for cell in opts:
            holes=pre if cell is None else pre+[cell]
            if d.sequence(holes)[-1]:
                root,*_=interface_language(d,outD,holes)
                outcomes=tuple(sorted(a+(b<<33) for a,b in enumerate_pairs(outD,root)))
                assert outcomes
                successes.append((None if cell is None else (prefix+cell[0],cell[1]),outcomes))
        assert successes
        return tuple(successes)
    actual={};statistics=[];zero_at_four=set()
    for refund,catalog in ((1,source[0]),(0,source[1])):
        positive=set();knownMasks=set()
        for case in catalog:
            holes=tuple(map(tuple,case['holes']))
            for s in case['masks']:
                inp=int(s,16);knownMasks.add(inp);res=compute(inp,refund)
                if refund and compute(inp,0):zero_at_four.add(inp)
                if res:positive.add(inp)
                for extra,outputs in res:
                    header=holes if extra is None else tuple(sorted(holes+(extra,)))
                    actual.setdefault(header,set()).update(outputs)
        statistics.append(dict(new_holes=refund,input_profiles=len(catalog),input_masks=len(knownMasks),
                               positive_masks=len(positive)))
    expected=known.read_bytes()
    if known.name.endswith('.zlib'):expected=zlib.decompress(expected)
    desired={tuple(map(tuple,c['holes'])):{int(m,16) for m in c['masks']} for c in json.loads(expected)}
    assert actual==desired and not zero_at_four
    ns,ed=packet(d);raw=ns+ed
    data=dict(prefix=prefix,band=h,no_new_hole_after_four=len(zero_at_four),statistics=statistics,output_profiles=len(actual),
              labels=sum(map(len,actual.values())),band_nodes=len(d.retained()),column_queries=len(d.frontier_caches),
              band_packet_bytes=len(raw),deflated_bytes=len(zlib.compress(raw,9)),
              budget_union_ops=allowed_one.cache_info().currsize,seconds=time.monotonic()-initial)
    print(json.dumps(data));out.write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':main()
