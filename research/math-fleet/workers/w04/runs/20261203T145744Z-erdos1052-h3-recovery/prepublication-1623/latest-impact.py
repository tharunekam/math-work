from pathlib import Path
import json,re,datetime
p=Path(__file__).resolve().parent
src=(p/'compose-closure.py').read_text().split('while True:')[0].replace("canonical-check.json","final-canonical.json")
exec(src)
cs=json.loads((p/'final-reduction-closure.json').read_bytes());verified={v:row['required_children'] for v,row in cs['verified_reductions'].items() if fam.get('reductions/'+v+'.lean')==row['blob']};required.update({n:set(h) for n,h in verified.items()})
while True:
 more={v.rsplit('.R',1)[0] for v in reductions if all(v+'.H'+str(i) in known for i in required[v])}-known
 if not more:break
 known.update(more)
tar=set(d['proof_path_blobs']);nodes={}
for k,(old,new) in d['family_delta_from_actual_C2_base'].items():
 if new is None or not k.startswith('proofs/'):
  nodes[k]={'classification':'nonadditive change; separate review required'};continue
 n=k[7:-5];chain=[n]
 while re.search(r'\.R\d+\.H\d+$',chain[-1]):chain.append(re.sub(r'\.R\d+\.H\d+$','',chain[-1]))
 common=next(x for x in chain if x in tar);stop=next((x for x in chain[1:chain.index(common)+1] if x not in known),None)
 nodes[k]={'classification':'proof file replacement' if old is not None else 'new proof file','first_common_target_ancestor':common,'first_unreachable_intermediate_even_in_upper_bound':stop,'cannot_newly_close_any_target_or_ancestor':bool(stop)}
out={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'canonical':d['canonical'],'reused_verified_reduction_blobs':len(verified),'family_entries':len(fam),'family_delta':nodes,'nearest_absent_even_under_relaxation':[n for n in tar if n not in known],'broader_ancestors_with_only_possible_composition':[n for n in tar if n in known],'all_new_family_files_cannot_newly_close_a_scoped_node':all(z.get('cannot_newly_close_any_target_or_ancestor') for z in nodes.values())}
(p/'final-sibling-impact.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
