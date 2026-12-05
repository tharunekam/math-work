"""Try shortest subpatterns of the two already proved descendants under their exact historical parent."""
from pathlib import Path
import gzip,hashlib,itertools,json,subprocess,tempfile,sys
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
historical=json.loads((R/'extraction/generalized-original-guards.json').read_bytes())[0]['original']
assert len(historical)==23
f=R/'input/inputs/formula.cnf';assert sha(f.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
patterns=[(202,240,217,234),(185,212,215,222,238)]
allq=[tuple(sorted(s)) for p in patterns for s in itertools.combinations(p,len(p)-1)]
budget=11001;label='source-pattern-probes'
if '--extend' in sys.argv:
 label='source-pattern-probes-extended';budget=55001
 old=json.loads((D/'source-pattern-probes.json').read_bytes())
 initial=[tuple(e['extra']) for e in old if not e['result']['complete']]
 triples=[tuple(sorted(s)) for s in itertools.combinations(patterns[1],3)]
 # An independently solved shorter pair from the earlier branch already implies supersets.
 known=[set(d['query']) for d in json.loads((R/'short-blockers/minimal-exclusions.json').read_bytes())]
 allq=[q for q in dict.fromkeys(initial+triples) if len(q)==4 or not any(s.issubset(q) for s in known)]
if '--residual' in sys.argv:
 label='two-unclosed-triples';budget=180001
 old=json.loads((D/'source-pattern-probes-extended.json').read_bytes())
 allq=[tuple(r['extra']) for r in old if not r['result']['complete']]
 assert set(allq)=={(185,212,222),(185,212,238)}
aud=[]
with tempfile.TemporaryDirectory() as td:
 temp=Path(td)/'v.u16'
 for q in allq:
  g=historical+list(q);cmd=[str(R/'original_tree'),str(f),str(temp),str(budget),*map(str,g)]
  r=subprocess.run(cmd,capture_output=True,text=True);o=json.loads(r.stdout);assert (r.returncode==0)==o['complete']
  one={'extra':q,'guard':g,'budget':budget,'result':o}
  if o['complete']:
   b=temp.read_bytes();assert len(b)==2*o['operations']
   check=subprocess.run([str(R/'checked_tree_clean'),str(f),str(temp),*map(str,g)],capture_output=True,text=True,check=True);v=json.loads(check.stdout)
   assert v['operations']==o['operations'] and v['verified'];gz=gzip.compress(b,mtime=0);dest=D/('short-'+'-'.join(map(str,q))+'.ptree.gz');dest.write_bytes(gz)
   one.update(verification=v,raw_sha256=sha(b),packed_sha256=sha(gz),packed=dest.name)
  aud.append(one);print(q,o,flush=True)
  (D/(label+'.json')).write_text(json.dumps(aud,indent=2)+'\n')
