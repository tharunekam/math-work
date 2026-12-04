import hashlib,json,pathlib,re,sys,collections
P=pathlib.Path.cwd().resolve()
sys.path.insert(0,str(P/"audit_prs/publicguard"));import research
R=research.MODULE_PREFIX; N=research.NAMESPACE
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
A=['audit_prs/publicguard/directioncomplete/'+v+'.lean' for v in ['SlopeThreeCore','DirectionBase','DirectionModularObstruction']]
A+=['audit_claims/w23-packets/48/FiberScaling.lean','root_cubic/NormEight.lean','root_cubic/NormEightWitness.lean','root_cubic/NormEightActual.lean','root_cubic/NormEightBad.lean','root_cubic/NormEightTen.lean']
A+=['audit_prs/publicguard/kloosterman2/'+v+'.lean' for v in ['KloFourier','KloMoment','KloTrace','KloConic']]
A+=['audit_claims/w23-packets/89/'+v+'.lean' for v in ['PackedBinary','PackedPrimitive','NormEightTrace','SmallConicWitness']]
A+=['root_cubic/NormEightFull.lean']
D={}; sources={}
def parse(path):
 raw=(P/path).read_bytes();src=research.strip_comments(raw.decode()).splitlines()
 stack=[[]];pending=[];cur=None;body=[];ctx=[];ss=blob(raw);sources[path]=ss
 def flush():
  nonlocal body,cur,ctx
  if cur is not None:
   content='\n'.join(body).rstrip()
   o=dict(origin=path,blob=ss,context=ctx,code=re.sub(r'([<≤])(?=[A-Za-z])',r'\1 ',content))
   D.setdefault(cur,o)
  body=[];cur=None;ctx=[]
 for idx,line in enumerate(src):
  if not line.strip():
   if cur:body.append(line)
   continue
  if line.startswith(('import ','namespace ')):flush();continue
  if line.startswith('section') and (line=='section' or line.startswith('section ')):
   flush();assert not pending;stack.append([]);continue
  if line=='end' or line.startswith('end '):
   flush();assert not pending
   if len(stack)>1:stack.pop()
   continue
  if line.startswith(('open ','variable ','universe ','noncomputable section')):
   flush();stack[-1].append(line);continue
  if line.startswith(('omit ','set_option ','@[')):
   flush();pending.append(line);continue
  match=re.match(r"^(?:noncomputable\s+)?(?:def|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b",line)
  if match:
   flush();cur=match[1];ctx=[x for s in stack for x in s];body=pending+[line];pending=[];continue
  assert cur is not None,(path,idx,line)
  body.append(line)
 flush()
for path in A:parse(path)
refs=set(D)
for name,entry in D.items():
 names=set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b",entry['code']))
 entry['deps']=sorted((names&refs)-{name})
seen={};order=[]
def visit(k):
 if k in seen:assert seen[k]!=1,k;return
 seen[k]=1
 for x in D[k]['deps']:visit(x)
 seen[k]=2;order.append(k)
visit('norm_plus_eight_at_least_eight')
print('Total closure and origins',len(order),dict(collections.Counter(D[k]['origin'] for k in order)))
assert len(order)<=256
def emit(p,names,previous):
 text='import OMAStatements.S_oeis_a401119\n'+''.join('import '+R+x+'\n' for x in previous)+'import Mathlib\n\nnamespace '+N+'\n\n'
 prev=None
 for k in names:
  row=D[k]
  if row['context']!=prev:
   if prev is not None:text+='end\n\n'
   text+='section\n\n'+'\n'.join(row['context'])+'\n\n';prev=row['context']
  text+=row['code']+'\n\n'
 text+='end\n\nend '+N+'\n'
 b=text.encode();(W/(p+'.lean')).write_bytes(b)
 row=dict(module=R+p,input_path='inputs/FleetResearch/W23/A401119/'+p+'.lean',bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=blob(b),guard_declarations=[N+'.'+k for k in names])
 assert len(names)<=64 and len(b)<=512*1024
 research.preflight(text,row,[R+t for t in previous]);return row
W=P/'root_cubic'/'90';W.mkdir(exist_ok=True)
labels=['NormFamilyAnalytic','NormFamilyCounting','NormFamilyGeometry','NormFamilyAllDegrees']
n=len(order);groups=[order[(i*n)//4:((i+1)*n)//4] for i in range(4)]
rows=[emit(labels[i],groups[i],labels[:i]) for i in range(4)]
(W/'rows.json').write_text(json.dumps(rows,indent=2)+'\n')
(W/'request.json').write_text(json.dumps({'sources':rows},indent=2)+'\n')
prov={'source_pins':sources,'scope':'Only named ordinary transitive declarations; dependency scan ignores comments, preserves each declaration and its scoped commands, and adds whitespace after < before identifier to avoid reserved-token conflicts. The kernel remains the authority on completeness.','rows':{labels[i]:[{'declaration':k,'source':D[k]['origin']} for k in groups[i]] for i in range(4)}}
(W/'provenance.json').write_text(json.dumps(prov,indent=2)+'\n')
print([(r['module'],len(r['guard_declarations']),r['bytes'],r['git_blob']) for r in rows])
