"""Bind the bounded local checks into one topologically sorted certificate."""
import json,sys
from pathlib import Path
base=Path(sys.argv[1])
partition=json.loads((base/'plan383-128.json').read_text())
inputs=[json.loads(p.read_text()) for p in sorted((base/'383chunks').glob('*.json'))]
gs=[];outer={}; totals={k:sum(x['total'][k] for x in inputs) for k in ('size','priced','edges','term')}
metrics={k:sum(x['metrics'][k] for x in inputs) for k in inputs[0]['metrics']}
metrics['composite_queries_summed_per_process']=metrics.pop('unique_composite_queries')
assert totals=={'size':152084,'priced':114793,'edges':152083,'term':37291},totals
for x in inputs:
 for group in x['groups']:
    i=group['id']; assert i==len(outer); start=len(gs);local=group['locals']
    for j,g in enumerate(local):
        deps=[outer[r['old']] if 'old' in r else start+r['local'] for r in g['deps']]
        assert all(d<start+j for d in deps)
        gs.append(dict(g,deps=deps))
    outer[i]=len(gs)-1
    earlier=partition['groups'][i]
    assert all(str(earlier[k])==str(local[-1][k]) for k in ['level','c','b','D','X','before','after','prior'])
assert len(outer)==1599 and sum(g['count'] for g in gs)==152084
assert max(g['count'] for g in gs)<=80
parents=[0]*len(gs)
for g in gs:
 for j in g['deps']:parents[j]+=1
assert parents==[1]*(len(gs)-1)+[0], 'not one complete rooted tree'
out={'original_packet':'55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6','original_template':'7c14a9f737c75763a522b7e8aab5193c46940dcc',
     'size':totals['size'],'edges':totals['edges'],'priced':totals['priced'],'terminal':totals['term'],
     'original_groups':len(outer),'bound':80,'metrics':metrics,'groups':gs}
(base/'partition383.json').write_text(json.dumps(out)+'\n')
print('Full reconstruction',len(gs),totals,metrics)
