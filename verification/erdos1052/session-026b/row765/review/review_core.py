from pathlib import Path
import ast,collections,copy,datetime,hashlib,json,os,re,subprocess
ROOT=Path('/workspace/scratch/448e01ac7b0a'); OLD=ROOT/'e1052-026b/row764'; NEW=ROOT/'e1052-026b/row765'; OUT=ROOT/'e1052-026b/review-765'
checks=[]
def need(x,label):
 checks.append({'label':label,'passed':bool(x)})
 if not x:raise ValueError(label)
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def rb(p):return p.read_bytes()
inv=json.loads((NEW/'preparation/inventory.json').read_text());need(len(inv['files'])==18,'exact eighteen frozen packet files')
need(inv['baseline']=='d60f73e55b8658d59faf05d8b05e6329fb90c292','accepted row764 completion baseline')
need(inv['claim_commit']=='51dc663efd59a08283aa81890889fff1f8e10d61','exact row765 claim commit')
files={x['path']:x for x in inv['files']}; oldmap={}; string_map={}; number_map={764:765,14653:5749,440:96,1119:1120,2251799813685248:4398046511104,78:95,369:392,672:633,51:42}
for name,row in files.items():
 got=ident(rb(NEW/name));need(all(got[k]==row[k] for k in got),'frozen file byte/hash/blob '+name)
 oldname=name.replace('765','764').replace('5749','14653');ob=rb(OLD/oldname);oi=ident(ob);oldmap[oldname]=oi
 for field in ['sha256','git_blob']:
  if oi[field]!=got[field]:string_map[oi[field]]=got[field]
 if oi['bytes']!=got['bytes']:number_map[oi['bytes']]=got['bytes']
paths=['verification/erdos1052/session-026b/row764/'+x for x in oldmap]
argv=['git','--no-replace-objects','-C',str(ROOT/'math-work'),'ls-tree','-r','-z',inv['baseline'],'--',*paths]
p=subprocess.run(argv,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stdout=subprocess.PIPE,stderr=subprocess.PIPE)
(OUT/'baseline-core-tree.stdout').write_bytes(p.stdout);(OUT/'baseline-core-tree.stderr').write_bytes(p.stderr)
need(p.returncode==0,'accepted baseline tree check exited zero')
entries={x.split(b'\t',1)[1].decode():x.split(b'\t',1)[0].decode() for x in p.stdout.split(b'\0') if x}
need(set(entries)==set(paths),'exact eighteen accepted baseline tree paths')
for name,oi in oldmap.items():need(entries['verification/erdos1052/session-026b/row764/'+name]=='100644 blob '+oi['git_blob'],'local accepted baseline Git membership '+name)
for name in inv['preserved_paths_byte_identical']:need(rb(NEW/name)==rb(OLD/name),'unchanged trusted baseline '+name)
need(rb(NEW/'review/ExpectedTypes765.lean')==rb(OUT/'ExpectedTypes765.lean'),'independent literal contracts copied exactly')
oldcert=re.findall(r'0x[0-9a-f]+',(OLD/'inputs/CellOrdinary14653.lean').read_text())[0];newcert=re.findall(r'0x[0-9a-f]+',(NEW/'inputs/CellOrdinary5749.lean').read_text())[0]
string_map.update({oldcert:newcert,oldcert[2:]:newcert[2:],'733a8feb231069906739533002955426888c8450':'51dc663efd59a08283aa81890889fff1f8e10d61'})
def transform_string(s):
 if s in string_map:return string_map[s]
 if re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}',s):return s
 return s.replace('764','765').replace('14653','5749').replace('440','96').replace('1119','1120')
class ParameterOnly(ast.NodeTransformer):
 def visit_Constant(self,node):
  if isinstance(node.value,str):return ast.copy_location(ast.Constant(transform_string(node.value)),node)
  if type(node.value) is int and node.value in number_map:return ast.copy_location(ast.Constant(number_map[node.value]),node)
  return node
python_deltas=[]
for name in ['generation/generate_modules.py','harness/generate.py','harness/build_manifest.py','harness/publish_owned.py','authentication/authenticate.py']:
 old=ast.parse((OLD/name).read_text());new=ast.parse((NEW/name).read_text());expected=ParameterOnly().visit(copy.deepcopy(old))
 need(ast.dump(expected,include_attributes=False)==ast.dump(new,include_attributes=False),'all AST operations/guards unchanged after independently pinned row parameters '+name)
 compile((NEW/name).read_text(),str(NEW/name),'exec');python_deltas.append({'path':name,'old':ident(rb(OLD/name)),'new':ident(rb(NEW/name)),'allowed_delta':'Only independently pinned row identities, original certificate/actions/cutoff and corresponding actual source file sizes/hashes; no nonconstant AST change.'})
for name in ['harness/verify.py','harness/setup_runtime.py']:
 compile((NEW/name).read_text(),str(NEW/name),'exec');need(True,'syntax compile without execution/bytecode '+name)
oldlean=(OLD/'generation/GenerateRow764.lean').read_text();expected=oldlean.replace(oldcert,newcert).replace('733a8feb231069906739533002955426888c8450','51dc663efd59a08283aa81890889fff1f8e10d61').replace('764','765').replace('14653','5749').replace('440','96').replace('2251799813685248','4398046511104').replace('1119','1120')
need(expected==(NEW/'generation/GenerateRow765.lean').read_text(),'whole Lean producer differs only in original row/claim parameters')
workflow=rb(NEW/'harness/prepared-workflow.yml');need((OLD/'harness/prepared-workflow.yml').read_text().replace('764','765').replace('733a8feb231069906739533002955426888c8450','51dc663efd59a08283aa81890889fff1f8e10d61')==workflow.decode(),'whole workflow retains accepted gates and changes only row/claim identity')
producer=(NEW/'generation/GenerateRow765.lean').read_text()
need('while !current.1.isEmpty do' in producer and 'unless current.1.isEmpty && current.2 == 0 do' in producer,'producer continues pending work after zero code and requires exact terminal pair')
need('if chunks >= 64 then' in producer,'producer retains maximum64 full segments')
need('[31, 223, 607]' in producer and '(55, some ⟨2048' in producer,'original full initial state retained')
# Execute only the isolated reviewed ownership predicate with in-memory fake ledger input.
pub=ast.parse((NEW/'harness/publish_owned.py').read_text());nodes=[n for n in pub.body if isinstance(n,ast.FunctionDef) and n.name in ['require','assert_current_claim']]
ns={'re':re,'SESSION':'sess-20261214-0607-026b','CLAIM':'h3_ordinary5749_row765_segmented_026b'};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<isolated ownership predicate>','exec'),ns)
class Ledger:
 def __init__(self,s):self.s=s
 def __truediv__(self,_):return self
 def read_text(self):return self.s
scope=ns['CLAIM'];session=ns['SESSION'];own=f'{scope}: CLAIMED({session}, 2026-12-14T11:30:00Z)';foreign=f'{scope}: CLAIMED(sess-foreign, 2026-12-14T11:31:00Z)'
led=subprocess.run(['git','--no-replace-objects','-C',str(ROOT/'math-work'),'show',inv['claim_commit']+':SWARM_STATE.md'],env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stdout=subprocess.PIPE,stderr=subprocess.PIPE)
need(led.returncode==0,'actual immutable claim ledger read-only retrieval')
cases=[('actual complete claim ledger',led.stdout.decode(),True),('exact own task',own,True),('table own task',f'| {scope} | CLAIMED({session}, stamp) | notes |',True),('status-first task',f'CLAIMED({session}, stamp) {scope}',True),('later foreign owner',own+'\n'+foreign,False),('missing claim','Root remains OPEN.',False),('suffix impersonation',own.replace(scope,scope+'_other'),False),('plain row only claim',f'row765: CLAIMED({session}, stamp)',False),('missing timestamp',f'{scope}: CLAIMED({session}, )',False),('ambiguous owners',own+f' CLAIMED(sess-other, later)',False),('unrelated other-row OPEN',own+'\nrow764: OPEN',True),('incidental root OPEN prose',own+'\nRoot remains OPEN; '+scope+' proof work continues.',True),('unrelated task with incidental own mention',own+'\n'+foreign+'\nh3_ordinary14653_row764_segmented_026b: CLAIMED('+session+', later) note '+scope,False)]
for status in ['OPEN','PROVED','PROVED_RELEASED','RELEASED','DEAD_END','SUBMITTED','MERGED','READY_FOR_PUBLISH']:
 cases.append(('later plain closed '+status,own+'\nrow765: '+status,False))
 cases.append(('later exact task closed '+status,own+'\n'+scope+': '+status,False))
ownership=[]
for label,s,want in cases:
 try:ns['assert_current_claim'](Ledger(s));actual=True
 except RuntimeError:actual=False
 need(actual==want,'ownership case '+label);ownership.append({'name':label,'expected':want,'observed':actual})
# Exercise only the non-native structural cursor validator on explicitly synthetic data.
control=ast.parse((NEW/'harness/generate.py').read_text());nodes=[n for n in control.body if isinstance(n,ast.FunctionDef) and n.name in ['need','unique_json','natural','cursor_data']]
cns={'json':json,'Counter':collections.Counter,'SESSION':session,'PACKED':int(newcert,16)};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<isolated cursor schema predicate>','exec'),cns)
word=int(newcert,16)>>7;digits=[]
while word:
 if word&1:digits.append(8);word>>=1
 else:digits.append(1 if word&2 else 0);word>>=2
code=0
for x in reversed(digits):code=x+9*code
schema_tests=[]
def synthetic(n):
 cs=[[[[0,None]],code//9**min(32*k,1120)] for k in range(n+1)]
 cs[0]=[[[55,{'lower':2048,'tags':[31,223,607],'ratio':[1,1]}]],code];cs[-1]=[[],0]
 return {'schema_version':1,'session_id':session,'row':765,'w':5749,'e':53,'mode':'ordinary','position':96,'packed':int(newcert,16),'cutoff':2**42,'encoded_actions':1120,'chunk_fuel':32,'max_segments':64,'segments':n,'fully_terminated':True,'cursors':cs}
def schema_case(label,data,want):
 try:cns['cursor_data'](json.dumps(data).encode());actual=True
 except (RuntimeError,ValueError,AssertionError):actual=False
 need(actual==want,'synthetic schema case '+label);schema_tests.append({'name':label,'expected':want,'observed':actual,'proof_claim':False})
for n in [35,36,64]:schema_case('bounded N'+str(n)+' permits continued zero-code pending work',synthetic(n),True)
for n in [34,65]:schema_case('out-of-bound N'+str(n),synthetic(n),False)
d=synthetic(36);d['cursors'][-1]=[[[0,None]],0];schema_case('nonempty final frontier',d,False)
d=synthetic(36);d['cursors'][35]=[[],0];schema_case('early terminal while later cursors remain',d,False)
d=synthetic(36);d['cutoff']=2**51;schema_case('stale original cutoff51',d,False)
d=synthetic(36);d['cursors'][1][1]+=1;schema_case('changed exact code suffix',d,False)
need(inv['expected_gate_formulas']=={'candidate_modules':'N+2','source_modules':'N+6','staged_lean_files':'N+7','native_objects':'N+7','full_cursors':'N+1','literal_contracts':3,'named_axiom_reports':'N+23','canonical_commands':'2*N+15','N':'Actual observed full-cursor segments, bound to immutable candidate commit before checking'},'exact dynamic native gate counts retained')
report={'schema':'e1052-row765-independent-core-review-v1','session_id':session,'status':'SOURCE_BOUND_ROW765_CORE_AND_READER_REVIEW_PASS_PENDING_GENERATION_NATIVE_GATE','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'claim_commit':inv['claim_commit'],'accepted_baseline':inv['baseline'],'checks_passed':len(checks),'blocking_findings':[],'checks':checks,'frozen_inventory':{'path':str(NEW/'preparation/inventory.json'),**ident(rb(NEW/'preparation/inventory.json'))},'frozen_files':inv['files'],'parameter_only_ast_reviews':python_deltas,'immutable_accepted_paths':inv['preserved_paths_byte_identical'],'baseline_tree':{'argv':argv,'exit_code':p.returncode,'stdout':ident(p.stdout),'stderr':ident(p.stderr)},'actual_claim_ledger':ident(led.stdout),'ownership_predicate_cases':ownership,'synthetic_schema_cases':schema_tests,'independent_contract':ident(rb(OUT/'ExpectedTypes765.lean')),'review_program':ident(Path(__file__).read_bytes()),'native_execution':False,'proof_accepted':False,'remote_mutations':False,'limitations':['Only syntax, immutable source bindings, exact parameter-only program comparison and isolated non-native schema/ownership predicates were evaluated.','Synthetic cursors exercise format and frontier guards only; they are not Lean candidates, semantic transitions or evidence of the eventual actual N.','The actual source candidate and dynamic command/module counts must be committed before the unchanged canonical gate.','Native compilation, literal type checks, standard-only named axiom audits, kernel replay and independent actual artifact authentication remain mandatory.']}
out=OUT/'core-packet-peer-review.json';out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(out),**ident(rb(out)),'checks_passed':len(checks),'ownership_cases':len(ownership),'schema_cases':len(schema_tests)},indent=2))
