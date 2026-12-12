from pathlib import Path
from fractions import Fraction
import ast,datetime,hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
ROOT=Path('/workspace/scratch/91ecf0fdc17d/proofscope-82f0');P=ROOT/'verification/erdos128/session-82f0';OUT=Path(__file__).resolve().parent/'siblings';OUT.mkdir(exist_ok=True)
def bind(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
gpath=P/'review/rational-squares/independent_square_review.py';assert bind(gpath.read_bytes())['sha256']=='9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af'
spec=importlib.util.spec_from_file_location('independent_graph',gpath);g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
raw=(P/'search/full-2-5/full-2-5-compressed.json').read_bytes();assert bind(raw)['sha256']=='41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943';packet=json.loads(raw);assert packet['alpha']=='2/5' and packet['orientation']==[]
leaves=[]
def walk(t,path):
 if t[0]=='b':
  _,n,b,ge,le=t;assert Fraction(b)==Fraction(1,2) and all(x in (0,1) for x in n);m=sum(x<<i for i,x in enumerate(n));walk(ge,path+[(m,1)]);walk(le,path+[(m,-1)])
 else:assert t[0]=='q';leaves.append((t,path))
walk(packet['tree'],[]);assert len(leaves)==1694
common=[(1724,1),(5308,1),(5368,1),(5788,1),(1692,-1),(5496,-1),(5182,1),(6497,-1),(5406,-1),(5391,-1),(4879,1)]
parent_rows=[[-x for x in g.bits(m)] for m in g.MAXIMAL]+[[int(v in g.HEAVY) for v in g.LABELS]]+[[sign*((m>>i)&1) for i in range(13)] for m,sign in common]
parent_betas=[-16]*20+[20]+[20*sign for _,sign in common]
adj=[[int((min(i,j),max(i,j)) in g.EDGES) for j in range(13)] for i in range(13)]
reports=[];child_rows={};child_betas={}
for idx,sign in [(28,1),(29,-1)]:
 leaf,path=leaves[idx];assert path==common+[(3568,sign)]
 p=ROOT/f'lemmas/E128Session82f0/FullExplicit/Baseline/Cell{idx:04d}.lean';s=p.read_text();rows=parent_rows+[[sign*((3568>>i)&1) for i in range(13)]];betas=parent_betas+[20*sign]
 assert ast.literal_eval(re.search(r'\{ row := (.*?)\n    beta',s,re.S).group(1).replace('tab ',''))==rows
 assert ast.literal_eval(re.search(r'beta := tab (\[[^\n]*\])',s).group(1))==betas
 d=s.split('def data : Leaf 33 :=',1)[1].split('set_option',1)[0];den=int(re.search(r'den := (\d+)',d).group(1));assert den>0
 products=[[int(i),int(j),str(Fraction(int(w),den))] for i,j,w in re.findall(r'⟨(\d+), (\d+), (\d+)⟩',d.split('products := tab ',1)[1].split('\n',1)[0])]
 squares=[[ast.literal_eval('['+a+']'),str(Fraction(int(w),den))] for a,w in re.findall(r'⟨tab \[([^\]]*)\], (\d+)⟩',d.split('squares := tab ',1)[1].split('\n',1)[0])]
 halves=[]
 for m,pivot,w,lo,hi in re.findall(r'⟨⟨(\d+), (\d+)⟩, (\d+), low(\d+), high(\d+)⟩',d.split('halves := tab ',1)[1].split('\n',1)[0]):
  assert lo==hi;duals=[]
  for kind in ['low','high']:
   b=re.search(r'def '+kind+lo+r' : Dual 33 :=\n(.*?)\n\n',s,re.S).group(1);dd=int(re.search(r'den := (\d+)',b).group(1));mass=ast.literal_eval(re.search(r'massCoeff := (.*)',b).group(1));rr=ast.literal_eval(re.search(r'row := tab (\[.*\])',b).group(1));cc=ast.literal_eval(re.search(r'coeff := tab (\[.*\])',b).group(1));count=int(re.search(r'terms := (\d+)',b).group(1));assert dd>0 and len(rr)==len(cc)==count
   dual=([[0,str(Fraction(mass,dd))]] if mass else [])+[[i+1,str(Fraction(c,dd))] for i,c in zip(rr,cc)];duals.append(sorted(dual))
  halves.append([int(m),int(pivot),str(Fraction(int(w),den)),*duals])
 assert ['q',[products,halves,squares]]==leaf and sum(Fraction(x[2]) for x in halves)==1
 child_rows[idx]=rows;child_betas[idx]=betas
 reports.append({'leaf_index':idx,'source':{'path':str(p.relative_to(ROOT)),**bind(p.read_bytes())},'denominator':str(den),'products':len(products),'squares':len(squares),'halves':len(halves),'all_Lean_emitted_coefficients_exactly_roundtrip_to_authenticated_packet':True,'signed_path':path})
staging=json.loads((P/'review/full-explicit-sibling-pair-staging.json').read_bytes());assert staging['common_signed_path']==[list(x) for x in common] and staging['split_mask']==3568
for f in staging['source_files']:
 b=(ROOT/f['path']).read_bytes();actual=bind(b);assert actual['bytes']==f['bytes'] and actual['sha256']==f['sha256'] and actual['git_blob']==f['git_blob_sha1']
parent_path=ROOT/'lemmas/E128Session82f0/FullExplicit/Baseline/Sibling0028.lean';parent=parent_path.read_text()
assert 'split_sound system (maskNormal 3568) 20 d1Graph\n    Cell0028.sound Cell0029.sound w hw hs' in parent
assert 'def system : LinearSystem 32 :=' in parent
child28=(ROOT/'lemmas/E128Session82f0/FullExplicit/Baseline/Cell0028.lean').read_text();child29=(ROOT/'lemmas/E128Session82f0/FullExplicit/Baseline/Cell0029.lean').read_text()
ps=re.search(r'def system : LinearSystem 32 := (.*)\n',parent).group(1)
cs28=re.search(r'def system : LinearSystem 33 := (.*)\n',child28).group(1);cs29=re.search(r'def system : LinearSystem 33 := (.*)\n',child29).group(1)
assert cs28=='('+ps+'.append (maskNormal 3568) 20)' and cs29=='('+ps+'.append (fun i => -maskNormal 3568 i) (-20))'
def integer(x):return str(x) if x>=0 else '('+str(x)+')'
def tab(xs):return 'tab ['+', '.join(xs)+']'
def rowtext(rs):return tab([tab([integer(x) for x in r]) for r in rs])
def betatext(bs):return tab([integer(x) for x in bs])
adjtext=rowtext(adj)
header='''/- Independent literal full-threshold sibling contract. Every branch row is
retained for a child; the parent retains precisely the eleven common rows.
No full tree or donor theorem is asserted. -/
set_option autoImplicit false
namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact
private def tab {α : Type} (xs : List α) : Fin xs.length → α := fun i => xs.get i
'''
conclusion='''∃ t : Fin 13 → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
      (∑ i : Fin 13, ∑ j : Fin 13, (expectedAdj i j : ℝ) * t i * t j) ≤
        (∑ i : Fin 13, w i)^2 / 25'''
split=(Path(__file__).resolve().parent/'split-helper.expected.lean').read_text().split('private def literalHolds',1)[1].rsplit('end E128Expected82f0',1)[0]
split='private def literalHolds'+split;split=split.replace('theorem exact_type (r : ℕ)','theorem split_exact_type (r : ℕ)')
def child_theorem(idx,name,prefix):
 ns=f'E128Session82f0.FullExplicit.Baseline.Cell{idx:04d}'
 return f'''theorem {name} (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin 33,
      0 ≤ ∑ i : Fin 13, (((40 * {prefix}Rows row i - {prefix}Betas row : ℤ) : ℝ) * w i)) :
    {conclusion} := by
  have hs : {ns}.literalSystem.Holds w := hrows
  rw [{ns}.system_match] at hs
  exact {ns}.sound w hw hs
\n'''
contracts=[]
for idx,label in [(28,'left'),(29,'right')]:
 guard=f'import E128Session82f0.FullExplicit.Baseline.Cell{idx:04d}\nimport E128Session82f0.FullExplicit.Assemble\n\n'+header
 guard+='private def expectedRows : Fin 33 → Fin 13 → ℤ := '+rowtext(child_rows[idx])+'\nprivate def expectedBetas : Fin 33 → ℤ := '+betatext(child_betas[idx])+'\nprivate def expectedAdj : Fin 13 → Fin 13 → ℤ := '+adjtext+'\n\n'
 guard+=child_theorem(idx,'exact_type','expected')+split+'end E128Expected82f0\n'
 p=OUT/(label+'.expected.lean');p.write_bytes(guard.encode());contracts.append({'role':label,'path':str(p),'binding':bind(guard.encode())})
guard='import E128Session82f0.FullExplicit.Baseline.Sibling0028\n\n'+header
for idx,prefix in [(28,'left'),(29,'right')]:guard+='private def '+prefix+'Rows : Fin 33 → Fin 13 → ℤ := '+rowtext(child_rows[idx])+'\nprivate def '+prefix+'Betas : Fin 33 → ℤ := '+betatext(child_betas[idx])+'\n'
guard+='private def expectedRows : Fin 32 → Fin 13 → ℤ := '+rowtext(parent_rows)+'\nprivate def expectedBetas : Fin 32 → ℤ := '+betatext(parent_betas)+'\nprivate def expectedAdj : Fin 13 → Fin 13 → ℤ := '+adjtext+'\n\n'
guard+='''private def parentLiteralSystem : LinearSystem 32 :=
  { row := expectedRows, beta := expectedBetas }
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem parentRowsMatch : ∀ i j,
    parentLiteralSystem.row i j = E128Session82f0.FullExplicit.Baseline.Sibling0028.system.row i j := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem parentBetasMatch : ∀ i,
    parentLiteralSystem.beta i = E128Session82f0.FullExplicit.Baseline.Sibling0028.system.beta i := by
  decide +kernel
private theorem parentSystemMatch : parentLiteralSystem =
    E128Session82f0.FullExplicit.Baseline.Sibling0028.system :=
  E128Session82f0.FullExplicit.system_ext _ _ parentRowsMatch parentBetasMatch
\n'''
guard+=f'''theorem exact_type (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin 32,
      0 ≤ ∑ i : Fin 13, (((40 * expectedRows row i - expectedBetas row : ℤ) : ℝ) * w i)) :
    {conclusion} := by
  have hs : parentLiteralSystem.Holds w := hrows
  rw [parentSystemMatch] at hs
  exact E128Session82f0.FullExplicit.Baseline.Sibling0028.sound w hw hs
\n'''
guard+=child_theorem(28,'left_exact_type','left')+child_theorem(29,'right_exact_type','right')+split+'end E128Expected82f0\n'
p=OUT/'parent.expected.lean';p.write_bytes(guard.encode());contracts.append({'role':'parent','path':str(p),'binding':bind(guard.encode())})
for c in contracts:
 s=Path(c['path']).read_text();assert s.count('/-')==s.count('-/') and 'beta=+/-' not in s and 'sorry' not in s and 'native_decide' not in s
report={'reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'ChatGPT, OpenAI GPT-6 Astra Pro','scope':'Actual baseline sibling leaves28/29 and eleven-ancestor-row parent only','packet':bind(raw),'original_labels':list(g.LABELS),'maximal_independent_masks':list(g.MAXIMAL),'heavy_original_labels':sorted(g.HEAVY),'independent_graph_source':bind(gpath.read_bytes()),'samples':reports,'parent_source':{'path':str(parent_path.relative_to(ROOT)),**bind(parent_path.read_bytes())},'exact_parent_prefix_and_opposite_last_child_appends_verified':True,'parent_signed_path':common,'parent_rows':32,'child_rows':33,'last_split_mask':3568,'contracts':contracts,'generic_split_guard_retains_only_two_child_theorem_premises':True,'child_guard_rows_roundtrip_to_actual_source_literals':True,'parent_guard_proves_literal_table_equality_by_finite_kernel_check':True,'all_contracts_uncompiled':True,'whole_domain_binding':False,'registered_stock_verdict':None,'review_script':bind(Path(__file__).read_bytes())}
(OUT/'independent-review.json').write_bytes((json.dumps(report,indent=2,sort_keys=True)+'\n').encode());print(json.dumps({'contracts':contracts,'review':bind((OUT/'independent-review.json').read_bytes()),'samples':reports},indent=2))
