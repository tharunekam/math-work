from pathlib import Path
import hashlib,json,subprocess,time,os,re
p=Path('/tmp/3727-1191/repair'); tc=Path('/workspace/scratch/6f9bb6004939/pinned-native/lean-4.33.1-linux/bin'); env=dict(os.environ, PATH=f'{tc}:{os.environ["PATH"]}',LEAN_PATH=str(p));
header='''import Init

/-! Isolate the two binary parser tokens enabled by the full Mathlib import. -/

def traceMinor (a b : Nat) : Prop := a ≤ b
def traceInitial (a b : Nat) : Prop := a ≤ b
infixl:50 " ≤m " => traceMinor
infix:25 " ≤i " => traceInitial

'''; cases=[(1012,'def example1012 (k m : Nat) (val : Nat → Nat) : Prop := 4^k≤m*val (4^k)'),(1237,'def example1237 (r k a m : Nat) (val : Nat → Nat) : Prop := ∀ i, a≤i → i<k → 4^(r+i)≤m*val (4^(r+i))'),(1249,'theorem example1249 (a i : Nat) (ai : a≤i) : a ≤ i := ai'),(1276,'def example1276 (a : Nat) : Nat → Prop := fun i => a≤i'),(1325,'def example1325 (m J : Nat) (val : Nat → Nat) : Prop := ∀ n≥J, 4^n≤m*val (4^n)'),(1417,'def example1417 (m J : Nat) (val : Nat → Nat) : Prop := ∀ n≥J, 4^n≤m*val (4^n)')]; tests={};src=header+'\n'.join(c for _,c in cases)+'\n';
for variant,body in [('original',src),('repaired',re.sub(r'≤(?=[im]\b)','≤ ',src[len(header):]))]:
 if variant=='repaired':body=header+body
 f=p/('Parser'+variant.capitalize()+'.lean');f.write_text(body);
 t=time.monotonic();cmd=[str(tc/'lean'),'-j1','--json','-DwarningAsError=true',str(f)];r=subprocess.run(cmd,capture_output=True,text=True,cwd=p,env=env);log=r.stdout+r.stderr;(p/(variant+'-parser.log')).write_text(log);errors=[]
 for l in log.splitlines():
  try:m=json.loads(l)
  except ValueError:continue
  if m.get('severity')=='error':errors.append({'case':cases[m['pos']['line']-header.count('\n')-1][0], 'message':m['data']})
 tests[variant]={'exit':r.returncode,'seconds':round(time.monotonic()-t,3),'errors':errors}
assert tests['original']['exit']==1 and [e['case'] for e in tests['original']['errors']]==[1012,1237,1249,1276,1325,1417],tests
assert tests['repaired']['exit']==0,tests
out={'scope':'Isolated parser reproduction under the two literal binary tokens of pinned Mathlib','lean':subprocess.check_output([tc/'lean','--version'],text=True).strip(),'tests':tests,'original_file_sha256':hashlib.sha256((p/'original.lean').read_bytes()).hexdigest(),'repaired_file_sha256':hashlib.sha256(next((p/'proofs').glob('*.lean')).read_bytes()).hexdigest(),'original_bytes':(p/'original.lean').stat().st_size,'repaired_bytes':next((p/'proofs').glob('*.lean')).stat().st_size,'import_source_locations':['Mathlib/Combinatorics/Matroid/Minor/Order.lean:51','Mathlib/Order/InitialSeg.lean:67'],'full_stock_replay':'pending separately'};(p/'parser-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
