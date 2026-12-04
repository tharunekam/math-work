"""Fill the bottom measured band with zero new holes and derive its exact overhang."""
import json,sys,time,zlib,hashlib
from pathlib import Path
from row_mdd import Relation
from symbolic_interfaces import interface_language,enumerate_pairs
from certify_caps import packet

def main():
    height=int(sys.argv[1]);partial,known,out=map(Path,sys.argv[2:]);lower=16-height
    assert lower>=2
    data=json.loads(zlib.decompress(partial.read_bytes()));reference=json.loads(known.read_bytes())
    d=Relation(lower);outD=Relation(1);outD.frontier_ids={0}
    inputs={};result={};start=time.monotonic();counts=[]
    for prof in data:
        holes=tuple(map(tuple,prof['holes']));dst=0
        for s in prof['masks']:
            if s not in inputs:
                n=int(s,16)
                pre=[(r,c) for r in range(2) for c in range(33) if n>>(33*r+c)&1]
                targets=[(1<<lower)-1]*33
                for r,c in pre:targets[c]&=~(1<<r)
                cur=d.zero
                for j,t in enumerate(targets):
                    cur=d.step(cur,t,j>=31)
                    if cur==0:break
                if cur:
                    assert cur==d.zero
                    root,*_=interface_language(d,outD,pre)
                    inputs[s]=root
                else:inputs[s]=0
            dst=outD.union(dst,inputs[s])
        if dst:
            masks={u+(v<<33) for u,v in enumerate_pairs(outD,dst)}
            result[holes]=masks;outD.frontier_ids.add(dst)
            counts.append(len(masks))
    ref={tuple(map(tuple,p['holes'])):{int(n,16) for n in p['masks']} for p in reference}
    assert result==ref
    ns,ed=packet(d);w=ns+ed
    rec=dict(upper_height=height,band_height=lower,partial_hole_sets=len(data),
             input_labels=sum(len(q['masks']) for q in data),distinct_boundary_inputs=len(inputs),
             admitted_boundary_inputs=sum(bool(k) for k in inputs.values()),
             output_hole_sets=len(result),output_labels=sum(counts),label_union_nodes=len(outD.retained()),
             band_witness_raw=len(w),band_witness_deflate=len(zlib.compress(w,9)),
             wall_seconds=time.monotonic()-start,**d.stats())
    out.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec))
if __name__=='__main__':main()
