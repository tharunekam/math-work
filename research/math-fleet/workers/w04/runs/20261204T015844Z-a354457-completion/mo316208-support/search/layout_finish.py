"""Attempt exact all-arity acyclic high-port closure of selected fixed gadget layouts."""
import argparse,json,time,sys
from collections import defaultdict
from pathlib import Path
from paired_cap import geometry
from translated_sat import cycle_sets
from three_bridge import pole_table
here=Path(__file__).parent;sys.path.insert(0,str(here.parent/'review'))
from F9_residual import all_tiles


def main(args):
    C,prefix,bulk,O,I,g=geometry();rows=json.loads((here/'C181-paired-cover/rows.json').read_text());records=[json.loads(l) for l in args.layouts.read_text().splitlines() if l];records.sort(key=lambda r:(-r['matching'],-r['covered'],-r['eligible_tiles']));stats=defaultdict(int);start=time.monotonic();seen=set();undecided=[]
    for rec in records:
        if time.monotonic()-start>args.seconds:break
        ids=tuple(rec['row_ids']);
        if ids in seen:continue
        seen.add(ids);keys=[tuple(rows[i][0])for i in ids];fixed=prefix+[e for k in keys for e in g[k]];assert not cycle_sets(bulk+fixed) and not pole_table(fixed)
        ou=sorted({a for a in O if a>=0 and a!=131}-{a for a,b in fixed});ins=sorted({b for b in I if b>=0 and b!=143}-{b for a,b in fixed});assert len(ou)==len(ins)==rec['required']
        tiles=all_tiles(ou,ins,args.limit)
        if tiles is None:stats['enumeration_limit']+=1;undecided.append(list(ids));continue
        stats['layouts_checked']+=1;sindex={(x,0):i for i,x in enumerate(ou)}|{(x,1):len(ou)+i for i,x in enumerate(ins)}
        masks=[];by_slot=defaultdict(list);edges=[]
        for _,_,tile in tiles:
            if cycle_sets(bulk+fixed+list(tile)):continue
            cols=[sindex[x,0]for x,y in tile]+[sindex[y,1]for x,y in tile];m=sum(1<<i for i in cols);idx=len(masks);masks.append(m);edges.append(tile)
            for col in cols:by_slot[col].append(idx)
        selected=[];nodes=0;timed=False
        def search(rem):
            nonlocal nodes,timed
            nodes+=1
            if nodes>args.nodes:timed=True;return None
            if not rem:
                hh=[e for i in selected for e in edges[i]]
                if not cycle_sets(bulk+fixed+hh):return hh
                stats['cyclic_integral']+=1;return None
            scan=rem;options=None
            while scan:
                b=scan&-scan;scan-=b;c=b.bit_length()-1
                fitting=[i for i in by_slot[c]if (masks[i]&rem)==masks[i]]
                if not fitting:return None
                if options is None or len(fitting)<len(options):options=fitting
            for i in options:
                selected.append(i);res=search(rem^masks[i]);selected.pop()
                if res is not None or timed:return res
            return None
        result=search((1<<(2*len(ou)))-1);stats['dfs_nodes']+=nodes
        if result is None:stats['unknown' if timed else 'infeasible']+=1;continue
        cap=fixed+result;assert not pole_table(cap) and not cycle_sets(bulk+cap)
        artifact={'C':C,'source':143,'sink':131,'edges':cap,'ordinary_hh':result,'rows':keys};(here/'upper-candidate.json').write_text(json.dumps(artifact)+'\n');stats['full_cap']=1;break
    args.output.write_text(json.dumps(dict(stats),indent=2)+'\n');args.output.with_suffix('.unresolved.json').write_text(json.dumps(undecided)+'\n');print(dict(stats),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--layouts',required=True,type=Path);p.add_argument('--output',required=True,type=Path);p.add_argument('--seconds',default=110,type=int);p.add_argument('--limit',default=19,type=int);p.add_argument('--nodes',default=3500,type=int);main(p.parse_args())
