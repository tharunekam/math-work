"""Bounded integral coordinates in nine proven full Mordell-Weil bases."""
import json,sys
from pathlib import Path
from near_pool_join import run,here
groups=json.loads((here/'near_pool_bases.json').read_text())['groups'];done=[]
r4,r5=map(int,sys.argv[1:3]);target=here/('near_full_'+str(r4)+'_'+str(r5)+'.json')
sat=(here/'near_sat.log').read_text().splitlines()
for d,g in groups.items():
 r=g['lower']
 if r!=g['upper'] or r<4:continue
 assert len([k for k in sat if k.startswith('d'+d+' success 1 change index 1 incomplete primes  points ')])==1
 e=run(int(d),g,full_box=r4 if r==4 else r5);assert e;done.append(e)
 print('d',d,'rank',r,'axes',len(e['results']),'tested',e['vectors_per_axis']*len(e['results']),'full',sum(len(s['wins']) for s in e['results']),flush=True)
out=dict(rank4_bound=r4,rank5_bound=r5,domains=done,total=sum(e['vectors_per_axis']*len(e['results']) for e in done),wins=sum(len(s['wins']) for e in done for s in e['results']))
target.write_text(json.dumps(out,separators=(',',':'))+'\n');print(out['total'],out['wins'])
