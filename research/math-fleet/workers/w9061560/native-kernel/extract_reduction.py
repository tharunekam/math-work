"""Replay the unchanged submitted reduction proof with the recorded canonical H4 definition in Init."""
import json,re,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent;w=here.parent;f=w/'balanced-repaired'
up=json.loads((f/'latest-canonical.json').read_text());q=json.loads((f/'verification.json').read_text())
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
pa=(w/'lint'/up['parent']).read_bytes();assert blob(pa)==up['parent_blob'];parent=pa.decode()
ns=re.search(r'^namespace (.+)$',parent,re.M)[1]
definition=parent[parent.index('def H4 : Prop :='):parent.index('theorem main :')].rstrip()
path=next(x for x in q['files'] if x.startswith('reductions/'));data=(f/path).read_bytes();assert blob(data)==q['files'][path]['git_blob']
text=data.decode();imp,rest=text.split('\n',1);assert imp=='import OMAReductions.'+ns.removeprefix('OMA.')
pref='''prelude
import Init.Core
import Init.Classical
import Init.Data.Fin.Basic
import Init.Data.Nat.Lemmas
import Init.TacticsExtra
import Init.RCases
import Init.Omega
macro "by_contra" h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h:ident => ?_))
'''
newns=re.search(r'^namespace (.+)$',rest,re.M)[1]
out=pref+'\nnamespace '+ns+'\n'+definition+'\nend '+ns+'\n'+rest+'\n#print axioms '+newns+'.main\n'
(here/'ReductionExact.lean').write_text(out)
record=dict(canonical_parent_file=up['parent'],canonical_parent_blob=up['parent_blob'],canonical_h4_source_sha256=hashlib.sha256(definition.encode()).hexdigest(),original_reduction_file=path,original_reduction_blob=blob(data),unchanged_source_after_import_sha256=hashlib.sha256(rest.encode()).hexdigest(),init_replay_sha256=hashlib.sha256(out.encode()).hexdigest(),original_theorem=newns+'.main',tactic_macro='by_contra h expands to apply Classical.byContradiction and intro h')
(here/'reduction-extraction.json').write_text(json.dumps(record,indent=2)+'\n')
