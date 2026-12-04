"""Split at anchor 16 and compare two-column seam languages exactly."""
import base64
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
import time
import zlib

from certify_caps import packet, windows, varint
from row_mdd import Relation

def core(archive, sequences, schedule=None):
    d = Relation(1)
    joins = {}
    @lru_cache(None)
    def matches(left, right, target16, target17):
        if not left or not right:
            return False
        if left == 1:
            return right == 1
        level = d.level[left]
        assert level == d.level[right]
        required = (target16 & 1) + 2*(target17 & 1)
        for a, a_child in enumerate(d.nodes[left]):
            if not a_child:
                continue
            for b, b_child in enumerate(d.nodes[right]):
                opposite = 2*(b & 1) + (b >> 1)
                if (a & opposite) or not b_child:
                    continue
                if level>2 and (a|opposite)!=required:
                    continue
                if matches(a_child,b_child,target16>>1,target17>>1):
                    return True
        return False
    plans = [zlib.decompress(base64.b64decode(archive[k+'_first_rejected']))
             for k in ('four','five')]
    survivors = []
    active = [list(range(len(s))) for s in sequences]
    for h in (schedule or range(1,17)):
        d.h = h
        d.zero = 1
        for lev in range(1,h+3):
            d.zero = d.mk(lev,(d.zero,0,0,0))
        d.frontier_ids.add(d.zero)
        @lru_cache(None)
        def component(targets):
            s = d.zero
            for t in targets:
                s = d.step(s,t,False)
                if not s:
                    break
            return s
        for k,(family,plan) in enumerate(zip(sequences,plans)):
            kept = []
            for i in (active[k] if schedule else range(len(family))):
                if not schedule and min(plan[i],16)!=h:
                    continue
                holes = family[i]
                target=[(1<<h)-1]*33
                for r,c in holes:
                    if r<h:
                        target[c] &= ~(1<<r)
                # Left anchors 0..15; east anchors reflected to 0..14.
                w=component(tuple(target[:16]))
                if w:
                    e=component(tuple(reversed(target[18:])))
                else:
                    e=0
                key=(w,e,target[16],target[17])
                if key not in joins:
                    joins[key]=matches(*key)
                live=joins[key]
                if live:
                    kept.append(i)
                    if h == 16:
                        survivors.append([k,i])
                assert live==(plan[i]>h), (k,i,h,live)
            if schedule:
                active[k]=kept
    return d, joins, matches.cache_info().currsize, survivors

def main():
    archive,old,lift,out=map(Path,sys.argv[1:5])
    schedule=tuple(map(int,sys.argv[5:]))
    assert not schedule or tuple(sorted(set(schedule)))==schedule and schedule[-1]==16 and schedule[0]>=1
    source=json.loads(archive.read_bytes())
    sequences=windows([old,lift])
    start=time.monotonic()
    d,joins,keys,live=core(source,sequences,schedule)
    nodes,steps=packet(d)
    ids={i:j for j,i in enumerate([0,1]+d.retained())}
    joinwire=bytearray(varint(len(joins)))
    for (a,b,t,u),good in sorted(joins.items()):
        for v in (ids[a],ids[b],t,2*u+int(good)):
            joinwire.extend(varint(v))
    wire=nodes+steps+joinwire
    if not schedule:
        plans=[zlib.decompress(base64.b64decode(source[k+'_first_rejected'])) for k in ('four','five')]
        sections=[nodes,steps,joinwire,*plans]
        final=b"RSC1"+b"".join(varint(len(z))+z for z in sections)
        (out/'split-five.rsc.zlib').write_bytes(zlib.compress(final,9))
    report=dict(tested_heights=schedule or "first failing height",coverage=list(map(len,sequences)),survivors=live,
                join_queries=len(joins),join_subproblems=keys,
                node_bytes=len(nodes),step_bytes=len(steps),join_bytes=len(joinwire),
                combined_bytes=len(wire),compressed_bytes=len(zlib.compress(wire,9)),
                wire_sha256=hashlib.sha256(wire).hexdigest(),
                wall_seconds=time.monotonic()-start,**d.stats())
    (out/('split-caps'+('' if not schedule else '-'+'.'.join(map(str,schedule)))+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))

if __name__=='__main__':
    main()
