"""Search physical triangle gluings for the single nonzero signed orbit flagged by the translated checker."""
import argparse,json,subprocess
from pathlib import Path
H=Path(__file__).resolve().parent
def main():
 p=argparse.ArgumentParser();p.add_argument('--work',type=Path,required=True);a=p.parse_args();w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
 j=json.loads((H/'conditional-lines-translated.json').read_bytes());tasks=[r for r in j['records'] if r['outcome']=='class-checker-obstruction']
 source=(H/'physical-plane-gluing.mjs').read_text().replace("from './stabilized-hulls.mjs'",'from '+json.dumps((H/'stabilized-hulls.mjs').as_uri()))
 source=source.replace('function test(d,suspect){','function test(d,suspect,t){')
 source=source.replace("if(d!==null){if(D[d]>=0||nonshort[d])throw Error('Not an open unary assumption');D[d]=D[neg[d]]=0;}", """if(t===0)throw Error('Expected nonzero signed line');
  for(const arm of [d,add(t,d),minus(t,d)])for(const s of [arm,neg[arm]]){
    if(D[s]>=0)throw Error('Native assignment present');
    D[s]=t;nonshort[rep[s]]=1;
  }
  nonshort[rep[t]]=1;""")
 source=source.replace('...corpus.excluded_short_directions,1446,320', '...'+json.dumps(sorted(set(json.loads((H/'nonvector-forbidden-sums.json').read_bytes())['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52})))
 source=source.replace("for(const {direction,witness} of tasks)","for(const {direction,witness,total} of tasks)").replace("test(direction,witness)","test(direction,witness,total)")
 (w/'runner.mjs').write_text(source);(w/'tasks.json').write_text(json.dumps([{'direction':r['d'],'total':r['t'],'witness':r['rounds'][-1]['witness']} for r in tasks]))
 subprocess.run(['node','--max-old-space-size=120',str(w/'runner.mjs'),str(H/'direct-census.json'),str(w/'tasks.json'),str(w)],check=True)
 for r in tasks:
  j=json.loads((w/(str(r['d'])+'.json')).read_bytes());print(r['d'],r['t'],bool(j['physical_contradiction']));r['physical_contradiction']=j['physical_contradiction']
 (w/'physical.json').write_text(json.dumps({'sample':323,'records':tasks},separators=(',',':'))+'\n')
if __name__=='__main__':main()
