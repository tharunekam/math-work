"""Inline the numeric D1 support draft without changing its declaration bodies.

Internal imports, non-stock global option directives, and comments are removed;
original attribution remains in one explicit header. Resource options are scoped
to the concrete expensive declarations. No registered target is invented.
"""
from pathlib import Path
import hashlib,json,re,ast
HERE=Path(__file__).resolve().parent;OWNED=HERE.parents[1];REPO=OWNED.parents[2]
sha=lambda x:hashlib.sha256(x).hexdigest()

def strip_comments(s):
 out=[];i=0
 while i<len(s):
  if s.startswith('/-',i):
   depth=1;i+=2;out.append(' ')
   while depth:
    assert i<len(s)
    if s.startswith('/-',i):depth+=1;i+=2
    elif s.startswith('-/',i):depth-=1;i+=2
    else:
     if s[i]=='\n':out.append('\n')
     i+=1
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 return ''.join(out)

def main():
 minimal=OWNED/'review/upstream-audit/e128-minimal-donor-semantics.lean'
 assert sha(minimal.read_bytes())=='6b145beb6bcd371908eae764307602368e44448d6bb45ea850fab736ab249349'
 files=[minimal,REPO/'lemmas/E128Session82f0/CompactSelection.lean']+[REPO/'lemmas/E128Session82f0/Compact'/f'{n}.lean' for n in ['Algebra','Capacity','Half','Certificate','Tree','Domain','ReconstructArithmetic','Reconstruct','NumericEncoding']]+[HERE/'full-domain-NumericData.lean']
 parts=[];rows=[];removed_options=[];scoped=[]
 expensive={'def d1Graph','private theorem d1Set_independent','private theorem d1Adj_eq'}
 for p in files:
  raw=p.read_bytes();lines=[]
  for line in raw.decode().splitlines():
   if line.startswith('import '):continue
   if line.startswith('set_option '):removed_options.append({'path':str(p.relative_to(REPO)),'line':line});continue
   lines.append(line)
  s=strip_comments('\n'.join(lines));s='\n'.join(line.rstrip() for line in s.splitlines());s=re.sub(r'\n[ \t]*\n(?:[ \t]*\n)+','\n\n',s).strip()+'\n'
  for head in expensive:
   pattern=r'(?m)^'+re.escape(head)+r'(?=\s|:)'
   if re.search(pattern,s):
    s=re.sub(pattern,'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'+head,s);scoped.append(head)
  assert chr(34) not in s
  parts.append(s);rows.append({'path':str(p.relative_to(REPO)),'input_bytes':len(raw),'input_sha256':sha(raw),'emitted_bytes':len(s.encode()),'emitted_sha256':sha(s.encode())})
 header='''import Mathlib
/- Original donor/certificate work: W9061604, W160, W17, @AmfixXx, @sanchan;
source cab699ae1168696a0bef6ff3be234429737df6b2. Exact integer encoding and
full-threshold extension: session sess-20261211-2255-82f0.
Uncompiled support-theorem candidate; no registered-root acceptance claimed. -/
'''
 ending='''
namespace E128Session82f0.Compact

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fullNumeric_checked : CheckTree d1BaseSystem d1Graph NumericData.fullTree := by
  decide +kernel

theorem alternateHeavySparseFull :
    W9061604VegaDonors.SparseOn true (W9061604VegaDonors.ImageRegion (3 : Fin 4)) := by
  apply d1Sparse_of_core
  intro w hw hs
  exact tree_sound NumericData.fullTree d1BaseSystem d1Graph fullNumeric_checked w hw hs

end E128Session82f0.Compact
'''
 text=header+'\n'.join(parts)+ending;out=HERE/'full-domain-NumericStandalone.lean';out.write_bytes(text.encode());code=strip_comments(text)
 lint=Path('/workspace/scratch/91ecf0fdc17d/upstream-audit-82f0/session-82f0/stock-policy/tools-lint.py');lint_raw=lint.read_bytes();tree=ast.parse(lint_raw)
 banned=None
 for n in tree.body:
  if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='BANNED' for t in n.targets):banned=ast.literal_eval(n.value);break
 assert banned is not None
 forbidden=[m.group(0) for pat in banned if (m:=re.search(pat,code))]
 option_failures=[]
 for m in re.finditer(r'\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?',code):
  name,val,has_in=m.group(2)or'',m.group(3)or'',m.group(4)
  if name not in ('maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize') or not val.isdigit() or not has_in:option_failures.append(m.group(0))
 assert not forbidden and not option_failures and chr(34) not in code and '\0' not in code
 manifest={'status':'COMPLETE_NUMERIC_D1_SUPPORT_DRAFT_SHARED_POLICY_SCAN_ONLY_NOT_FULL_STOCK_VERDICT','source_files':rows,'source_bytes':len(text.encode()),'source_sha256':sha(text.encode()),'source_path':str(out.relative_to(REPO)),'cap_bytes':524288,'remaining_cap_bytes':524288-len(text.encode()),'double_quotes_after_comment_removal':0,'unchanged_stock_banned_regexes_sha256':sha(lint_raw),'forbidden_regex_matches':forbidden,'set_option_policy_failures':option_failures,'removed_global_options':removed_options,'scoped_resource_options_for':sorted(scoped)+['theorem fullNumeric_checked'],'original_declaration_bodies_unchanged_except_comments_and_options':True,'final_complete_check':'CheckTree d1BaseSystem d1Graph NumericData.fullTree','final_donor_statement':'SparseOn true (ImageRegion (3 : Fin 4))','additional_order_alpha_halfspace_assumptions':False,'registered_erdos128_root_proved':False,'full_stock_filename_catalog_import_type_checks_not_run':True,'lean_compile_kernel_literal_type_and_axioms_pending':True,'minimal_semantics_source_sha256':sha(minimal.read_bytes()),'numeric_data_source_sha256':sha((HERE/'full-domain-NumericData.lean').read_bytes()),'numeric_frame_sha256':sha((HERE/'full-domain-numeric-v2.bin').read_bytes()),'builder_sha256':sha(Path(__file__).read_bytes())}
 p=HERE/'full-domain-numeric-source-manifest.json';p.write_bytes((json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode());print(json.dumps({'bytes':manifest['source_bytes'],'remaining':manifest['remaining_cap_bytes'],'source_sha256':manifest['source_sha256'],'manifest_sha256':sha(p.read_bytes()),'stock_shared_forbidden_patterns':forbidden,'stock_shared_option_failures':option_failures},indent=2))
if __name__=='__main__':main()
