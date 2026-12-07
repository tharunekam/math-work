"""Validate all physical orbit representatives against the original proof and its independent replay."""
import hashlib,json,base64,zlib
from pathlib import Path
a=json.load(open('complete-517-orbits.json'));orbits=json.load(open('pivot-orbits.json'))
fn=next(v for k,v in a.items() if k.endswith('base64'))
original=json.loads(zlib.decompress(base64.b64decode(fn)));roots={(i,min(o)) for i,s in enumerate(orbits) for o in s['orbits']}
R=[];peers={(x['case'],z):x for x in original['cases'] for z in x['transported_pivots']}
for ff in sorted(Path('results-composite').glob('*.tsv')):
 t=ff.read_text().split();assert len(t)==10 and t[-1]=='excluded'
 case,z,quads,h,m,degree,nodes0,nodes,leaves=map(int,t[:9]);assert degree==nodes0 and 0<leaves<=nodes and (case,z) in roots
 assert quads==peers[case,z]['candidate_quads']
 R.append(list(map(int,t[:9])))
assert {(x[0],x[1]) for x in R}==roots and len(roots)==len(R)==517
raw=b''.join((' '.join(map(str,t))+'\n').encode() for t in R);p=dict(status='all 517 physical automorphism orbit representatives independently excluded',first_proof='47e6b04e7c7de90fa276f11d291e1cddababb365',algorithm='physically enumerated three-spaces, simultaneous cap and secant tests in both orders, compulsory mate grouping, projected pivot-line feasibility',columns=['case','pivot','possible_single_maximum_quadrangles','first_high','first_mate','initial_options','tried','nodes','leaves'],physical_pivots=sum(len(o) for s in orbits for o in s['orbits']),root_cases=len(R),distinct_initial_options=sum(v[5] for v in R),nodes=sum(v[7] for v in R),leaves=sum(v[8] for v in R),sha256=hashlib.sha256(raw).hexdigest(),zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode())
print({k:v for k,v in p.items() if k not in ('zlib_base64','columns')});Path('uniform-second-replay.json').write_text(json.dumps(p,indent=2)+'\n')
