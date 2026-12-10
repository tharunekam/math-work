"""Find covers by units occurring in source-bound refutations."""
import json,gzip,hashlib
from collections import Counter
from pathlib import Path
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
import numpy as np
z=gzip.decompress(Path('supports-all.json.gz').read_bytes())
assert hashlib.sha256(z).hexdigest()=='7b641052a7a37e6ddd89645c49b9bf26f82c0b59cde59aa2608fa790a8a63f11'
cases=json.loads(z)
assert [c['index'] for c in cases]==list(range(990))
words=[c['word'] for c in cases]
assert len(set(words))==990
used=[];cov=[];refs=[]
for i,c in enumerate(cases):
 ix=sorted({j-9538 for row in c['parents'] for j in row if 9538<=j<9552})
 m=sum(1<<k for k in ix)
 ok=[j for j,w in enumerate(words) if (w^words[i])&m==0]
 assert i in ok
 assert all(all(cases[j]['units'][k]==c['units'][k] for k in ix) for j in ok)
 refs.append(sum(map(len,c['parents'])))
 used.append(ix);cov.append(ok)
print('widths',Counter(map(len,used)),'coverage',Counter(map(len,cov)))
print('373',cov[373],'best',sorted([(len(c),i,refs[i]) for i,c in enumerate(cov)],reverse=True)[:8])
A=csc_matrix(np.array([[int(j in c) for j in range(990)] for c in cov],dtype=np.float64).T)
data=[]
for name,w in [('count',np.ones(990)*1e6+np.array(refs)/5),('cost',np.array(refs)+1e-5)]:
 res=milp(w,integrality=np.ones(990),bounds=Bounds(0,1),constraints=LinearConstraint(A,lb=1),options=dict(time_limit=5))
 assert res.success
 sel=[i for i in range(990) if res.x[i]>.5]
 assert {x for i in sel for x in cov[i]}==set(range(990))
 print(name,len(sel),sum(refs[i] for i in sel),max(refs[i] for i in sel),373 in sel)
 data.append(dict(objective=name,count=len(sel),references=sum(refs[i] for i in sel),selected=sel))
out=dict(uncompressed_input_sha256=hashlib.sha256(z).hexdigest(),all_references=sum(refs),plans=data,certificates=[dict(index=i,refs=refs[i],positions=used[i],covers=cov[i]) for i in range(990)])
Path('coverage.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
short=[0,1,2,3,4,5,6,7,8,9,11,14,15,16,17,18,19,20,23,24,28,29,50,54,61,62,75,78,80,84,180,181,182,183,184,185,186,187,188,189,191,192,195,196,197,198,200,204,209,259,260,261,262,263,264,265,266,267,268,269,330,331,332,333,336,337,345,346,347,348,354,444,453,465,510,513,530,534,560,563,564,570,571,572,573,576,578,585,586,587,588,594,750,751,752,753,754,756,757,758,759,762,765,766,767,768,770,774,813,829,830,831,832,833,834,835,836,837,838,839,843,855,900,901,902,903,904,906,907,908,909,910,911,912,915,916,917,918,919,920,924,963,975]
assert len(set(short))==len(short)==143
selected=[i for i in data[1]['selected'] if set(cov[i]).intersection(short)]
target=sorted(set().union(*(cov[i] for i in selected)))
assert set(target)-set(short)=={60,63,905}
assert len(selected)==73 and sum(refs[i] for i in selected)==10029
plan=dict(selected=selected,short=short,target=target,coverage={k:cov[k] for k in selected},positions={k:used[k] for k in selected})
Path('short-cover.json').write_text(json.dumps(plan,indent=2)+'\n')
