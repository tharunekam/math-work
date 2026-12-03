from pathlib import Path
import subprocess,json,re,collections
p=Path(__file__).resolve().parent;d=json.loads((p/'canonical-check.json').read_bytes());c=d['candidate_parent'];root='Erdos1052.erdos_1052'
rows=subprocess.check_output(['git','-c','protocol.allow=never','-C',str(p.parent/'local-candidate-v2/checkout'),'ls-tree','-r','-z',c,'--','proofs','reductions'])
fam={}
for row in rows.split(b'\0'):
 if row:
  info,name=row.split(b'\t',1);path=name.decode()
  if path.startswith(('proofs/'+root+'.','reductions/'+root+'.')):fam[path]=info.decode().split()[2]
for path,(a,b) in d['family_delta_from_actual_C2_base'].items():
 if b:fam[path]=b[1]
 else:del fam[path]
assert len(fam)==d['all_canonical_family_entries']
proofs={s[7:-5] for s in fam if s.startswith('proofs/')}; reductions={s[11:-5] for s in fam if s.startswith('reductions/')}; known=set(proofs); rounds=0
required=collections.defaultdict(lambda:{1,2})
for key in proofs|reductions:
 for m in re.finditer(r'\.R\d+\.H(\d+)(?=\.|$)',key):
  redid=key[:m.start()]+m[0].split('.H')[0]
  if redid in reductions:required[redid].add(int(m[1]))
while True:
 more={v.rsplit('.R',1)[0] for v in reductions if all(v+'.H'+str(i) in known for i in required[v])}-known
 if not more:break
 known.update(more);rounds+=1
scope=list(d['proof_path_blobs'])
out={'canonical':d['canonical'],'rule':'For every merged reduction assume H1 and H2, required by the pinned stock lint, and every higher child directly witnessed in a canonical proof or reduction path; omit unwitnessed H3/H4. Close visible proofs under these deliberately weaker assumptions. Any absent node is also absent under the true equal-or-stronger obligations.','source':'tools/lint.py:617-620','direct_proof_count':len(proofs),'reduction_count':len(reductions),'upper_bound_closed_nodes':len(known),'fixed_point_rounds':rounds,'each_exact_or_ancestor_in_upper_bound':{n:n in known for n in scope},'delta':list(d['family_delta_from_actual_C2_base'])}
(p/'compositional-closure.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
