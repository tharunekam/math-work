from pathlib import Path
import re,subprocess,json,time,hashlib
p=Path(__file__).resolve().parent
cases=(p/'unconstrained-23-28.in').read_text().splitlines()
records=[]
for i in (0,1,2,3,4,7,10,16,25,52,80,125,140,230,400,600):
 result={}
 for bin in ('rigid','rigid-columns'):
  start=time.monotonic()
  r=subprocess.run([str(p/bin),'15000000','0','5000'],input=(cases[i]+'\n').encode(),stdout=subprocess.PIPE,check=True)
  data=r.stdout.decode().strip();s=data.split()
  assert (s[2] in ('range-exhausted','exhausted')) and 'profiles=0' in s and 'geometry=0' in s
  result[bin]={'states':int(s[1]),'stdout':data,'seconds':round(time.monotonic()-start,4)}
 assert result['rigid']['stdout'].split(' roots=')[1].split(' profiles=')[0]==result['rigid-columns']['stdout'].split(' roots=')[1].split(' profiles=')[0]
 records.append({'id':i,'dimension':cases[i].split()[1],'results':result})
metric=lambda key:sum(x['results'][key]['states'] for x in records)
r={'control':json.loads((p/'columns-controls.json').read_bytes()),'source_sha256':hashlib.sha256((p/'rigid-columns.cpp').read_bytes()).hexdigest(),'prior_states':metric('rigid'),'new_states':metric('rigid-columns'),'fixed_root_interval':[0,5000],'real_cases':records,'rule':'In each column crossing an active rectangle at the sweep line, all cells above its top must be covered by unplaced rectangles. Their vertical side lengths must therefore contain a subset summing to the remaining height. Panel zero retains its genuine fixed vertical orientation.'}
(p/'columns-benchmark.json').write_text(json.dumps(r,indent=2)+'\n');print(r['prior_states'],r['new_states'],r['control'],flush=True)
