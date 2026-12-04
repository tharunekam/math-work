from pathlib import Path
from itertools import combinations
from math import prod,isqrt,gcd
import json,subprocess,hashlib,time,tempfile
P=Path(__file__).resolve().parent;S=P.parent/'rectangle-ci';cfg=json.loads((S/'domain.json').read_text());exe=P/'rectangle-test';A=list(range(1,66));X=list(range(1,31));oracle={}
for abc in combinations(A,3):
 xs=[x for x in X if (n:=prod(a*x+1 for a in abc))==isqrt(n)**2]
 if len(xs)>=2:oracle[abc]=xs
# The original oracle was built from the first 65 actual source coefficients, which include gaps.
OA=list(map(int,(P.parent/'independent-route/join-small-A.txt').read_text().split()));OX=list(map(int,(P.parent/'independent-route/join-small-X.txt').read_text().split()));full={}
for abc in combinations(OA,3):
 xx=[x for x in OX if (n:=prod(a*x+1 for a in abc))==isqrt(n)**2]
 if len(xx)>=2:full[abc]=xx
assert len(full)==98;old={tuple(r[:3]):r[4:] for line in (P.parent/'independent-route/join-small.tsv').read_text().splitlines() if (r:=list(map(int,line.split())))};assert full==old
out={'original_gmp_pooled_oracle':{'positive_rows':98,'all_rows_equal':True,'notes':'Exact direct isqrt over all triples of the first 65 observed coefficients and 30 input values.'},'native_sha256':hashlib.sha256((S/'rectangle.cpp').read_bytes()).hexdigest(),'controls':[],'calibrations':[]}
with tempfile.TemporaryDirectory() as t:
 p=Path(t);f=p/'x';f.write_text(''.join(f'{n}\n' for n in X));k=p/'known';k.write_text('');
 def run(N,a,b,x,seed,threshold,cap):
  q=subprocess.run([str(exe),str(N),str(a),str(b),str(x),str(seed),str(threshold),'30','500000',str(cap)],capture_output=True,text=True,check=True);rows={tuple(r[:3]):r[4:] for l in q.stdout.splitlines() if (r:=list(map(int,l.split())))};return rows,dict(word.split('=',1) for word in q.stderr.split())
 rows,stats=run(65,1,63,f,k,2,108000000000);want={abc:xx for abc,xx in oracle.items() if gcd(*abc)==1};assert rows==want and stats['status']=='bounded_complete';out['controls'].append({'primitive_65x30_rows':len(rows),'all_rows_equal':True})
 _,stats=run(65,1,63,f,k,2,sum(65-i-1 for i in range(1,64)));assert stats['status']=='partial_probe_cap' and stats['processed']=='1';out['controls'].append({'one_row_probe_cap':stats})
 f.write_text('97\n');k.write_text('1\t5\t26\t3\t1\t4\t24\n');rows,stats=run(65,1,63,f,k,3,108000000000);assert rows=={(1,5,26):[1,4,24,97]};out['controls'].append({'known_seed_new_x_exact':rows[1,5,26]})
 excluded=set(map(int,(S/'exclude.txt').read_text().split()));values=[i for i in range(4097,16385) if i not in excluded];cal=values[::186][:64];f.write_text(''.join(f'{n}\n' for n in cal))
 for i,shard in enumerate(cfg['shards']):
  rows,stats=run(8192,shard['a_min'],shard['a_max'],f,S/'known.tsv',3,108000000000);assert stats['status']=='bounded_complete';out['calibrations'].append({'shard':i,'sample_rows':len(cal),'seconds':float(stats['seconds']),'probes':int(stats['probes']),'linear_native_projection_seconds':round(float(stats['seconds'])*len(values)/len(cal),2)})
(P/'receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(out['calibrations'],out['controls'][0],flush=True)
