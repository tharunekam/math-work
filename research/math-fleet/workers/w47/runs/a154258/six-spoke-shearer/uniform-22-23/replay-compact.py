"""Regenerate byte-identical uniform 22/23 JSON from compact free-coordinate certificates.
Run in the prior targeted archive working directory, with the three new cap JSON
and uniform-choices.txt alongside the inherited target2_refine.py.
"""
from target2_refine import *
from hashlib import sha256
from verify_adaptive_22_23 import verify_adaptive_record
for f in ('m1-bounds.json','extra-bounds.json','large-bounds.json'):
 for r in json.load(open(f)):
  key=frozenset(r['S']);i=int(r['m']==3);v=list(R[key]);assert v[i]==r['old'];v[i]=r['new'];R[key]=tuple(v)

def run(line):
 p,u,F,minimum,count,rows=line.split();p=int(p);u=tuple(map(int,u.split(',')));count=int(count);rows=int(rows);fs=[tuple(map(int,s.split(','))) for s in F.split(';')]
 records=[solve(p,u,f,22+p) for f in fs];assert len(fs)==1
 out=dict(parity=p,U=u,k=22+p,full_count=count,old_positive=count,positive=count,minimum=minimum,records=records,unresolved=[],tested=1,verified_loss_rows=rows)
 out=json.loads(json.dumps(out));verify_adaptive_record(out);return out
if __name__=='__main__':
 with ProcessPoolExecutor(4) as ex: out=list(ex.map(run,open('uniform-choices.txt')))
 assert len(out)==56 and len({(r['parity'],tuple(r['U'])) for r in out})==56
 b=(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode();assert sha256(b).hexdigest()=='5ae058b24333c926bbe2c33131e0a474d3811e3d33212f1755207b98e295244a'
 Path('uniform-22-23-replay.json').write_bytes(b)
 print('PASS exact compact replay',len(out),sum(r['verified_loss_rows'] for r in out),sum(r['full_count'] for r in out))
