"""Try guard-adaptive direct original AP certificates, complementary to the split and fixed-order searches."""
from pathlib import Path
import gzip,json,sys,subprocess
here=Path(__file__).resolve().parent
roots=json.loads(gzip.decompress((here.parents[1]/'historical-six/projected-units/catalogue14/secondary/source-guards.json.gz').read_bytes()))
q=json.loads((here/'red-cohorts/plan.json').read_bytes());excluded={1242,1705,1218}
admissible=[int(k)for k in q['guards']if int(k)not in excluded]
# Higher already-forced red count makes source-AP branch widths shrink sooner.
admissible.sort(key=lambda i:(-len(q['guards'][str(i)]),-len(roots[i]),i))
out=here/'new-direct';out.mkdir(exist_ok=True);reqs=out/'requests';reqs.mkdir(exist_ok=True)
offset=int(sys.argv[1]);stride=int(sys.argv[2]);count=int(sys.argv[3]);limit=int(sys.argv[4]);hits=[]
for i in admissible[offset::stride][:count]:
 guard=roots[i];ident=str(i);req=reqs/(ident+'.json');req.write_text(json.dumps(dict(id=ident,guard=guard)));p=out/(ident+'.json')
 if not p.exists():subprocess.run([sys.executable,str(here/'native_branch.py'),str(req),str(limit),str(out)],check=True)
 r=json.loads(p.read_bytes());assert r['guard']==guard
 if r['exit']==20:hits.append(dict(id=i,guard=guard,words=r['replay']['nodes'],raw_sha256=r['raw_sha256'],file=ident+'.u16.gz'));(out/f'results-{offset}.json').write_text(json.dumps(hits,indent=2)+'\n')
