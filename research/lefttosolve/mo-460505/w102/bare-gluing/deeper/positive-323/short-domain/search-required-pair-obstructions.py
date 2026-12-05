"""Find explicit overfull noncollinear hulls for additional compulsory signed-line packages."""
from pathlib import Path
import argparse,json,subprocess
H=Path(__file__).resolve().parent
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--work',type=Path,required=True);p.add_argument('--all-open',action='store_true');a=p.parse_args();w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
 census=json.loads((H/'signed-secondary-census.json').read_bytes())['records']
 tasks=[]
 for i,r in enumerate(census):
  if r['direct_status']:continue
  rounds=r['translated_rounds'];last=rounds[-1]
  if not last['status'] and not a.all_open:continue
  tasks.append({'id':i,'orbits':r['initial_orbits'],'w':last.get('witness')})
 source=(H/'physical-plane-gluing.mjs').read_text().replace("from './stabilized-hulls.mjs'",'from '+json.dumps((H/'stabilized-hulls.mjs').as_uri()))
 ns=sorted(set(json.loads((H/'nonvector-forbidden-sums.json').read_bytes())['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52})
 source=source.replace('...corpus.excluded_short_directions,1446,320','...'+json.dumps(ns)).replace('function test(d,suspect){','function test(d,suspect,orbits){')
 tag='  const present='
 add="""  for(const [arm,t] of orbits){
    for(const d of [arm,add(t,arm),minus(t,arm)])for(const u of [d,neg[d]]){
      if(D[u]>=0&&D[u]!==t)throw Error('Conflicting line');D[u]=t;nonshort[rep[u]]=1;
    }
    nonshort[rep[t]]=1;
  }
"""
 assert source.count(tag)==1;source=source.replace(tag,add+tag);mark='for(const {direction,witness} of tasks){';source=source[:source.index(mark)]+"""for(const {id,orbits,w} of tasks){
 const p=outDir+'/'+id+'.json';if(existsSync(p))continue;
 const result=test(null,w,orbits);
 writeFileSync(p,JSON.stringify({id,orbits,trials:result.trials,physical_contradiction:result.physical_contradiction})+'\\n');
 console.log(id,JSON.stringify(orbits),Boolean(result.physical_contradiction));
}
"""
 (w/'runner.mjs').write_text(source)
 for task in tasks:
  (w/'case.json').write_text(json.dumps([task]));subprocess.run(['node','--max-old-space-size=112',str(w/'runner.mjs'),str(H/'direct-census.json'),str(w/'case.json'),str(w)],check=True)
 (w/'evidence.json').write_text(json.dumps({'sample':323,'records':[json.loads((w/(str(t['id'])+'.json')).read_bytes()) for t in tasks]},separators=(',',':'))+'\n')
if __name__=='__main__':main()
