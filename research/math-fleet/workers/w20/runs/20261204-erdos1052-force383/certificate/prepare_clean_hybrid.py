"""Apply observed Lean linter suggestions without suppressing any diagnostic."""
from pathlib import Path
import json,hashlib,re
H=Path(__file__).resolve().parent;W=H.parent.parent
base=W/'w20-force383/assembled/both-hybrid-combined-slices96-pruned'
changes=[
('simpa [zero] using positive','simp [zero] at positive'),
('field_simp [den] <;> ring','field_simp [den]; ring'),
('field_simp [den.ne\'] <;> ring','field_simp [den.ne\']; ring'),
("field_simp [hs.ne'] <;> ring","field_simp [hs.ne']"),
('simp only [List.all_cons, head, tail] <;> rfl','simp only [List.all_cons, head, tail]; rfl'),
('simp [collectValidChildren, List.all_cons, List.filter_cons, ha, hv, ih, ht]','simp [collectValidChildren, List.all_cons, ha, hv, ih]'),
('simp [ih, List.replicate_succ]','simp [List.replicate_succ]'),
('simp only [if_pos rfl, truncated_map_zero, truncated_divisor_count, if_true]','simp only [truncated_map_zero, truncated_divisor_count, if_true]'),
('simp only [mul_assoc, mul_comm, mul_left_comm]','simp only [mul_comm, mul_left_comm]'),
('and_left_comm, and_comm]','and_comm]'),
('childrenFused, stepGate] <;> rfl','childrenFused, stepGate]; rfl')]
s=(base/'proof.lean').read_text();fd=s.index('namespace FleetCertificate.ForestChunks');a=s[:fd];post=s[fd:];hits=[]
for old,new in changes:
    hits.append([old,new,a.count(old)]);assert a.count(old) in (1,2);a=a.replace(old,new)
s=a+post
d=W/'w20-force383/assembled/both-hybrid96-clean';d.mkdir(exist_ok=True)
(d/'proof.lean').write_text(s);(d/'manifest.json').write_text(json.dumps({'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_bytes':len(s.encode()),'full_numerical_plan_and_target_byte_identical':True,'based_on':base.name,'changes':hits,'status':'LOCAL_CANDIDATE_NOT_OFFICIALLY_ACCEPTED'},indent=2)+'\n')
# The full prelude, including the canonical root interface, is checked here.
# The first ga declaration is an actual closed finite forest and exercises the
# double-tag verifier. No second-root exclusion is claimed by this smoke file.
m=re.search(r'^private theorem ha\d+ .*$|^theorem ha\d+ .*$|^private theorem ha\d+:.*$',post,re.M)
if not m:
 print('need first numerical declaration');print(post[post.index('private theorem verifySplit'):post.index('private theorem verifySplit')+1200]);raise SystemExit(1)
end=post.find('\n',m.start());tag=re.search(r'\b(ha\d+)\b',m[0])[1]
small=a+post[:end]+f'\n#print axioms {tag}\nend FleetCertificate.ForestChunks\n'
out=W/'verifier-w20/clean-hybrid-exact-prelude';out.mkdir(exist_ok=True);(out/'probe.lean').write_text(small)
q=json.loads((W/'verifier-w20/exact-import/probe_request.json').read_text());q.update(source_sha256=hashlib.sha256(small.encode()).hexdigest(),purpose='Compile all optimized proof declarations and one real subtree against the exact canonical import after removing the reported mathlib style warnings. Not a full root or target claim.',requested_helper_axiom_reports=['FleetCertificate.ForestChunks.'+tag])
(out/'probe_request.json').write_text(json.dumps(q,indent=2)+'\n')
print(tag,len(small.encode()),len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
