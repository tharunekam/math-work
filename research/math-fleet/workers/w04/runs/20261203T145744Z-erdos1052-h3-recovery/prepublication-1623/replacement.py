from pathlib import Path
import tempfile,subprocess,json,os,urllib.request,hashlib,re,datetime
p=Path(__file__).resolve().parent
can=json.loads((p/'final-canonical.json').read_bytes());fg=can['family_delta_from_actual_C2_base'];k=next(k for k in fg if k.startswith('proofs/Erdos1052.erdos_1052.R2.'));src=(p/'refine-closure.py').read_text();xx='def native_wants('+src.split('def native_wants(')[1].split('with tempfile.TemporaryDirectory')[0];exec(xx.replace('timeout=25','timeout=25'))
old,new=[v[1] for v in fg[k]];out={'path':k,'previous_blob':old,'updated_blob':new,'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'proof_declarations':{}}
with tempfile.TemporaryDirectory(prefix='w04-replaced-proof-') as t:
 subprocess.run(['git','-C',t,'init','--bare','--quiet'],check=True)
 try:
  native_wants(t,[old,new])
  for s in (old,new):
   src=subprocess.run(['git','-c','protocol.allow=never','-C',t,'cat-file','blob',s],check=True,capture_output=True).stdout
   assert hashlib.sha1(b'blob '+str(len(src)).encode()+b'\0'+src).hexdigest()==s
   code=re.sub(r'/\-.*?\-/','',src.decode(),flags=re.S);ss='\n'.join(line.split('--')[0] for line in code.splitlines());matches=re.findall(r'(?m)^\s*(theorem|lemma)\s+(?:_root_\.)?(?:OMA\.)?solution\s*:\s*(.*?)\s*:=',ss,flags=re.S)
   out['proof_declarations'][s]={'source_sha256':hashlib.sha256(src).hexdigest(),'bytes':len(src),'theorem_goals':[' '.join(q[1].split()) for q in matches],'imports':re.findall(r'^import +([^\n]+)',code,re.M)}
  a,b=[out['proof_declarations'][s] for s in (old,new)];out['same_nonempty_solution_goal']=bool(len(a['theorem_goals'])==1 and a['theorem_goals']==b['theorem_goals'] and [k for k in a['imports'] if k.startswith('OMAReductions.')] == [k for k in b['imports'] if k.startswith('OMAReductions.')])
 except Exception as e:out['error']=repr(e)
(p/'replacement-proof-goals.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
