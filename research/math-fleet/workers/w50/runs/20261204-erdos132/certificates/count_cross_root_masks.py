from pathlib import Path
from collections import defaultdict, Counter
from projected_domains import Domains
import sys,json
folder=Path(__file__).resolve().parent
if not (folder/'models.tsv').is_file():folder=Path('audit_repos/coverage').resolve()
data=Domains(folder)
for file in map(Path,sys.argv[1:]):
    counts=Counter();local=set();current=None;total=full_weight=0;max_local=0
    def flush():
        global total,full_weight,max_local
        total+=len(local);max_local=max(max_local,len(local))
        for ref in local:
            counts[ref]+=1
            full_weight+=len(data.groups[ref[0]][1])
        local.clear()
    for line in file.open():
        tag,rr,*fields=line.split();r=int(rr)
        if current!=r:
            flush();current=r
        if tag=='P':x,c=map(int,fields[:2]);fields=fields[2:]
        else:x,c=None,0
        for subset in map(int,fields):local.add(data.signature(r,subset,x,c))
    flush()
    unique_weight=sum(len(data.groups[g][1]) for g,order,pal in counts)
    top={str(v):sum(1 for c in counts.values() if c>=v) for v in [2,4,8,16,32,64,128,256,512]}
    pair={'file':file.name,'root_placements':total,'global_placements':len(counts),'max_root':max_local,
          'all_cell_terms':full_weight,'unique_cell_terms':unique_weight,'reuse_at_least':top,
          'hottest':[[list(k),v,len(data.groups[k[0]][1])] for k,v in counts.most_common(15)]}
    for cutoff in [2,5,10,25,50,100]:
        hot=[(k,n) for k,n in counts.items() if n>=cutoff]
        pair['reuse_'+str(cutoff)]={'shared_slots':len(hot),'saved_cell_terms':sum((n-1)*len(data.groups[k[0]][1]) for k,n in hot),'saved_definitions':sum(n-1 for k,n in hot)}
    result=file.with_suffix('.reuse.json');result.write_text(json.dumps(pair,indent=2)+'\n');print(json.dumps(pair),flush=True)
