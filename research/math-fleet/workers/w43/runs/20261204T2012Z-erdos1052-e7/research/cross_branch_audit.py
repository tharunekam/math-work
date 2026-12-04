#!/usr/bin/env python3
"""Read-only comparison of accepted Erdos1052 reduction hypotheses. Text matches are candidates only."""
from pathlib import Path
import collections, hashlib, json, re, subprocess, sys
repo=Path(sys.argv[1]); ref=subprocess.check_output(['git','-C',str(repo),'rev-parse',sys.argv[2]],text=True).strip()
base='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2'
ls=subprocess.check_output(['git','-C',str(repo),'ls-tree','-r',ref,'proofs','reductions'],text=True)
proofs={}; reductions={}; stm={}; digest_index=collections.defaultdict(list); children={}; parents=collections.defaultdict(list); skipped=[]
for ln in ls.splitlines():
 meta,path=ln.split('\t',1); category,_,name=path.partition('/'); key=name.removesuffix('.lean')
 if not name.startswith('Erdos1052.erdos_1052.') or not name.endswith('.lean'):continue
 dest=proofs if category=='proofs' else reductions; dest[key]=meta.split()[-1]
p=subprocess.Popen(['git','-C',str(repo),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
# Hypothesis declarations in the accepted format use a top-level def H1, H2, ...
# Keep every proof-independent token after dropping ordinary comments and spacing.
decl=re.compile(r'^def (H\d+)\s*:\s*Prop\s*:=',re.M)
next_decl=re.compile(r'^(?:(?:private |protected |noncomputable |local )*(?:def|abbrev|theorem|lemma|namespace|section|end|open|attribute|instance|example|variable|class|structure|inductive|set_option)\b|@\[|#|/[-!]|--)',re.M)
for red, blob in reductions.items():
 p.stdin.write((blob+'\n').encode());p.stdin.flush();head=p.stdout.readline().split();s=p.stdout.read(int(head[-1])).decode();p.stdout.read(1)
 matches=list(decl.finditer(s)); main=re.search(r'^theorem main\b(.{0,12000}?)\s*:=\s*by',s,re.M|re.S)
 if not matches or not main or any(not re.search(r'(?<![\w.])'+m[1]+r'\b',main[1]) for m in matches):skipped.append(red);continue
 ids=[]
 for m in matches:
  nxt=next_decl.search(s,m.end());body=s[m.end():nxt.start() if nxt else len(s)].strip();body=re.sub(r'--[^\n]*','',body).strip();key=red+'.'+m[1];ids.append(key)
  normalized=' '.join(body.split()); digest=hashlib.sha256(normalized.encode()).hexdigest()
  stm[key]=(digest,len(normalized));digest_index[digest].append(key)
 children[red]=ids;parents[red.rsplit('.',1)[0]].append(red)
p.stdin.close();p.wait()
# Establish graph closure using exact upstream IDs alone before looking for matches.
closed=set(proofs); deriv={}
while True:
 before=len(closed)
 for red, kids in children.items():
  par=red.rsplit('.',1)[0]
  if par not in closed and all(k in closed for k in kids):closed.add(par);deriv[par]=red
 if len(closed)==before:break
same=[]
for node,(digest,n) in stm.items():
 if not(node==base or node.startswith(base+'.')) or node in closed:continue
 if n<35:continue
 matches=[k for k in digest_index[digest] if k in closed and k!=node]
 if matches:same.append({'target':node,'normalized_length':n,'statement_digest':digest,'sources':[{'id':t,'direct_proof_blob':proofs.get(t),'closed_by_reduction':deriv.get(t)} for t in matches]})
# Hypothetical reachability if individual text matches are confirmed in Lean.
expanded=closed|{x['target'] for x in same};additions={}
while True:
 before=len(expanded)
 for red,kids in children.items():
  par=red.rsplit('.',1)[0]
  if par not in expanded and all(k in expanded for k in kids):expanded.add(par);additions[par]=red
 if len(expanded)==before:break
report={'upstream_ref':ref,'accepted_family_reductions':len(reductions),'accepted_family_proof_files':len(proofs),'parsed_reductions':len(children),'unparsed_count':len(skipped),'target_unparsed_reductions':[x for x in skipped if x.startswith(base)],'formal_hypothesis_statements':len(stm),'root_is_directly_proved':base in proofs,'root_is_closed_by_exact_id_composition':base in closed,'textual_candidates_count':len(same),'hypothetical_root_closure_if_all_text_matches_valid':base in expanded,'candidate_extra_closed_nodes':[{'id':k,'via':v} for k,v in additions.items() if k==base or k.startswith(base+'.')],'candidates':same,'scope':'Text comparisons, not Lean proofs. Local namespace constants or coercions can change semantics. No claims or other branches edited; each reuse candidate requires exact type and import-policy checks.'}
path=Path(sys.argv[3]);path.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k not in ('candidates','candidate_extra_closed_nodes','scope')}));print('extra closures',len(report['candidate_extra_closed_nodes']));print('first candidates',[(x['target'][len(base):],len(x['sources'])) for x in same[:20]])
