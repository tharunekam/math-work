"""Construct and exactly check a recorded neutral core plus its explicit digons."""
import argparse,json
from pathlib import Path
from paired_cap import geometry
from translated_sat import cycle_sets
from three_bridge import pole_table
p=argparse.ArgumentParser(description=__doc__);p.add_argument('folder',type=Path);p.add_argument('record',type=Path);p.add_argument('output',type=Path);args=p.parse_args();C,prefix,bulk,O,I,_=geometry(True,False);table=[]
with (args.folder/'rows.txt').open() as f:
    next(f)
    for l in f:
        v=list(map(int,l.split()));table.append([(v[i],v[i+1])for i in range(2,len(v),2)])
reports=[json.loads(l)for l in args.record.read_text().splitlines()if l];r=max(reports,key=lambda x:x['score_with_digons']);es=[e for i in r['rows']for e in table[i]];forward=sum(b<0 for a,b in es);reverse=sum(a<0 for a,b in es);assert forward==reverse+1
out_free={a for a in O if a>=0}-{a for a,b in es};in_free={b for b in I if b>=0}-{b for a,b in es};pool=sorted((out_free&in_free)-{143});pool=pool[:len(pool)//2*2];digons=[e for a,b in zip(pool[::2],pool[1::2])for e in [(a,b),(b,a)]];cap=prefix+es+digons;assert not pole_table(cap);cycles=cycle_sets(bulk+cap);oo=sorted(out_free-set(pool));ii=sorted(in_free-set(pool));assert len(oo)==len(ii)==101-r['score_with_digons'];result={'C':C,'score':r['score_with_digons'],'edges':cap,'source':143,'sink':oo[0]if len(oo)==1 else None,'missing_out':oo,'missing_in':ii,'digon_edges':digons,'cycle_sizes':[len(c)for c in cycles],'exact_empty_poles':True,'low_out':sorted(-a for a,b in cap if a<0),'low_in':sorted(-b for a,b in cap if b<0),'selected_rows':r['rows']};args.output.write_text(json.dumps(result)+'\n');print('score',result['score'],'missing_out',oo,'missing_in',ii,'cycles',len(cycles),'digons',len(pool)//2)
