from pathlib import Path
import hashlib,json,shutil,sys
base=Path(__file__).resolve().parent.parent
target='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4'
parent=target.rsplit('.',1)[0]; split=target+'.R1'; ns='OMA.R_'+split.replace('.','_')
canonical=Path(sys.argv[1]).read_bytes()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert blob(canonical)=='fed3527ea7c3182327813dc1d80cbc78b6fcfbeb'
h4=canonical.decode().split('def H4 : Prop :=\n',1)[1].split('\n\n',1)[0]
last='  joined 4 4 ∨ joined 5 3';assert h4.endswith(last) and 'g 11 12 13 = false' in h4
o=base/'packet';(o/'proofs').mkdir(parents=True,exist_ok=True);(o/'reductions').mkdir(exist_ok=True)
red='import OMAReductions.R_'+parent.replace('.','_')+'\n\n/-! Split the orientation of the ordered triple (0, 1, 2). -/\n\nnamespace '+ns+'\n\n'
for child,sign in [('H1','false'),('H2','true')]:
 red+='def '+child+' : Prop :=\n'+h4[:-len(last)]+'  (g 0 1 2 = '+sign+') →\n'+last+'\n\n'
red+='theorem main : H1 → H2 → OMA.R_'+parent.replace('.','_')+'''.H4 := by
  intro h1 h2 g
  dsimp only
  intro hp noT5 hasF5 noF6 base branch
  cases hx : g 0 1 2
  · exact h1 g hp noT5 hasF5 noF6 base branch hx
  · exact h2 g hp noT5 hasF5 noF6 base branch hx

end '''+ns+'\n'
(o/'reductions'/(split+'.lean')).write_text(red)
manifest={}
for code,child in [('0120','H1'),('0121','H2')]:
 case=base/'replay/cases'/code/'7';row=json.loads((case/'candidate.json').read_bytes())
 assert row['units'][-1]==[0,1,2,code=='0121'] and row['units'][6]==[11,12,13,False]
 dest=o/row['path'];shutil.copyfile(case/'candidate.lean',dest)
 assert dest.name==split+'.'+child+'.lean' and row['blob']==blob(dest.read_bytes())
 manifest[child]=row
sources={}
for f in sorted(o.glob('*/*.lean')):
 s=f.read_bytes();assert len(s)<=524288
 sources[str(f.relative_to(o))]={'sha256':hashlib.sha256(s).hexdigest(),'bytes':len(s),'git_blob':blob(s)}
(o/'index.json').write_text(json.dumps({'purpose':'Exact two-way exhaustive proof of H4, source awaiting unchanged stock checker','target':target,'sources':sources,'branches':manifest},indent=2)+'\n')
print([(k,v['bytes']) for k,v in sources.items()])
