from pathlib import Path
import json,hashlib,datetime
D=Path(__file__).resolve().parent;R=D.parents[1];rows=[]
def add(source,out,seed,summary,**kw):
 a=R/source;b=D/out
 rows.append(dict(input=source,input_sha256=hashlib.sha256(a.read_bytes()).hexdigest(),output=str(b.relative_to(R)),output_sha256=hashlib.sha256(b.read_bytes()).hexdigest(),seed=seed,status=summary,**kw))
add('c/ratio6/ct-conics/direct-pair/pairing.m','six-direct-repeat.txt',2498595787,'The editor retained the previous program. This repeated direct pairing run timed out at 299.5 s and was server-truncated. Not counted as new arithmetic or as a quartic search.',pairing_value=None)
add('general/ratio2/matching-points/point_search_8404992.m','two-integral-minimise.txt',1779659923,'Copied input and verified the entire program in a fresh tab. Confirmed integral cover, timed out at 299.4 s during unconditional minimisation. No minimal model or search result.',point_count=None)
add('root/magma-brave/two-integral-direct.m','two-integral-direct.txt',1779660795,'Bypassed minimisation, enabled GRH only for discovery, and searched at Bound=1,DenominatorBound=2,NPrimes=40. Magma returned an empty set in this finite calculation. No global nonexistence or rank conclusion.',bounded_points_returned=0)
extra=D/'checkpoint16-extra-runs.json'
if extra.exists():
 for v in json.loads(extra.read_text()):add(**v)
(D/'checkpoint16-receipt.json').write_text(json.dumps(dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),browser='Brave',service='https://magma-maths.org/calc/',version='Magma V2.30-1',rows=rows),indent=2)+'\n')
