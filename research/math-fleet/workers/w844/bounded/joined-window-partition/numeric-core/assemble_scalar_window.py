"""Bind each checked scalar segment to the originally registered E4 first window."""
from pathlib import Path
import hashlib,json,re,sys,subprocess
p=Path(__file__).resolve().parent
prefixname='ScalarFull'
data=json.loads((p/(prefixname+'.json')).read_text())
raw=next((p/'plane-segmented/proofs').glob('*.lean')).read_text()
pre=raw.split('namespace W844MiddleSlice4_1.RowCertificate\n',1)[0]
target='proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.lean'
fixed=(p.parent/'fixed-plane-repair'/target).read_text()
pre=pre.replace(pre.splitlines()[0],fixed.splitlines()[0],1)
def authored(name,ns):
 s=(p/(name+'.lean')).read_text();a=s.index('namespace '+ns+'\n');end='end '+ns+'\n';z=s.index(end,a)+len(end)
 return s[a:z].strip()+'\n\n'
scns='W844MiddleSlice4_1.ScalarBlockChain';rns='W844MiddleSlice4_1.ScalarRows'
body=authored(prefixname,rns)
for j,row in enumerate(data['rows']):
 S,A=row['S'],row['A'];v=row['values'];marker=f'theorem s{A} : raw {S} {A} = ({row["sum"]} : Int) :='
 ind=body.index(marker)+len(marker);stop=body.index('trivial⟩',ind)+len('trivial⟩')
 assert 'collect 30110134441897' in body[ind:stop]
 rhs=' '.join(f'({q})' for q in v);proofs=' '.join(f'c{j}_{i}.down' for i in range(len(v)))
 body=body[:ind]+f'\n  rowTotals {S} {A} {rhs} {proofs}'+body[stop:]
s=pre+authored('ScalarBlockChain',scns)+authored('ScalarRows',rns)+authored('SymbolicScalarRouting',rns)+body
footer='section\n'+fixed.split('section\nnamespace W844Interval4_1\n',1)[1]
footer=footer.replace('section\n','section\nnamespace W844Interval4_1\n',1)
for c in data['checkpoints']:
 A,S,n,end=c['A'],c['S'],c['n'],c['end'];v=c['sum'];start=footer.index('private theorem delta'+str(end)+' : ');k=footer.index(' := by\n',start)+len(' := by\n');z=footer.index('\n\ntheorem m',k)
 expr='0'
 for j in reversed(range(n)):
  expr=f'({rns}.raw {S} {A+S*j} + {expr})'
 rewrites=', '.join(f'{rns}.s{A+S*j}' for j in range(n))
 replacement=f'  rw [← W844MiddleSlice4_1.Joined.run_eq {S} {n} {A}]\n  change {expr} = ({v} : ℤ)\n  rw [{rewrites}] <;> decide'
 footer=footer[:k]+replacement+footer[z:]
out=s+footer;out=out.replace('The signed-prefix calculation combines the two ordered cutoff lists and keeps the periodic sieve data for all segments of each width.','Each signed segment is verified in consecutive prime groups; their scalar totals and boundary states compose to the original signed-prefix calculation.')
b=out.encode();dst=p/'scalar-bounded'/target;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
assert len(b)<=524288,(len(b),len(pre.encode()))
assert out.count('private noncomputable def c')>=len(data['rows'])*len(data['groups'])
assert out.count('private theorem delta')==len(data['checkpoints'])
assert out.count('theorem OMA.solution')==1
manifest={'target':target,'source_sha256':hashlib.sha256(b).hexdigest(),'source_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'checkpoints':len(data['checkpoints']),'segments':len(data['rows']),'certificates':len(data['groups'])*len(data['rows']),'old_parent':str(fixed.splitlines()[0]),'numeric_sum':sum(c['sum'] for c in data['checkpoints']),'prerequisite_blob':'dd91ffe3e8c7310ffdad032d5ad957592ac75e78','provenance':['Khai-Hoan Nguyen-Dang','@tushargupta-hy','@VestigeClub','@tharunekam'],'scope':'Private mathematical candidate. Full OMA.solution needs a complete official kernel verdict.'}
print(manifest,flush=True)
for n in ('tools','data','reductions'):
 link=dst.parent.parent/n
 if not link.exists():link.symlink_to(p.parent/'four-clean'/n,target_is_directory=True)
cmd=[sys.executable,'tools/lint.py',target,'data/catalog.json'];r=subprocess.run(cmd,cwd=dst.parent.parent,capture_output=True,text=True);manifest['lint']={'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
(p/'scalar-bounded-scope.json').write_text(json.dumps(manifest,indent=2)+'\n')
assert r.returncode==0 and json.loads(r.stdout)['ok'],r.stdout[-1200:]
