from pathlib import Path
import sys,json,hashlib,subprocess,datetime
p=Path(__file__).resolve().parent
name='W844MiddleSlice4_1.RowCertificate'
source=(p/'JoinedTwoSegmentCertificate.lean').read_text()
head,body=source.split('namespace '+name+'\n',1)
body=body.split('end '+name+'\n',1)[0]
parts=body.strip().split('\n\n');shared=[];checks=[];glue=[]
for block in parts:
 if 'private noncomputable def check' in block:
  key=block[block.index('private noncomputable def ')+len('private noncomputable def '):].split()[0]
  checks.append((key,block))
 elif block.startswith(('private theorem tail','theorem segment_', 'theorem registered_total')):
  glue.append(block)
 else:shared.append(block)
print([b.splitlines()[0][:48] for b in glue],flush=True)
assert len(checks)==16 and len(glue)==21
pre='module\n'
def write(mod,deps,blocks,reports):
 s=pre+''.join('public import '+dep+'\n' for dep in deps)+'\n@[expose] public section\nlocal notation "ℕ" => Nat\nlocal notation "ℤ" => Int\n\nnamespace '+name+'\nopen W844Large4 Prepared Joined SegmentSplit\n'+'\n\n'.join(blocks).replace('private ','')+'\nend '+name+'\n'+''.join('#print axioms '+name+'.'+a+'\n' for a in reports)
 (p/(mod+'.lean')).write_text(s)
 return {'module':mod,'depends':deps,'declarations':reports,'sha256':hashlib.sha256(s.encode()).hexdigest()}
rows=[write('RowSharedValues',['JoinedSegmentSplit'],shared,[])]
for nm,b in checks:rows.append(write('Row_'+nm,['RowSharedValues'],[b],[nm]))
rows.append(write('RowCompleteSegments',[r['module'] for r in rows[1:]],glue,['segment_983040','segment_1015808','registered_total']))
(p/'modular-row-sources.json').write_text(json.dumps({'single_source_sha256':hashlib.sha256(source.encode()).hexdigest(),'modules':rows},indent=2)+'\n')
if '--verify' in sys.argv:
 passed={}
 for row in rows:
  nm=row['module']
  if any(not passed.get(k,k=='JoinedSegmentSplit') for k in row['depends']):continue
  proc=subprocess.run([sys.executable,p/'core_verify.py',nm],cwd=p)
  passed[nm]=proc.returncode==0
  (p/'modular-compiled.json').write_text(json.dumps(passed,indent=2)+'\n')
 sys.exit(0 if len(passed)==len(rows) and all(passed.values()) else 1)
