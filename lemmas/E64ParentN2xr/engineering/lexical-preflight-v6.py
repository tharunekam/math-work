#!/usr/bin/env python3
"""Read-only V6 static preflight using unchanged trusted-lint AST rules.
This deliberately does not reload the full upstream catalog or ancestry. The
full stock checker must still validate those and compile the exact candidate.
"""
import ast, hashlib, json, os, re
from pathlib import Path
here=Path(__file__).resolve().parent
trusted=here/'trusted-lint-1de186.py'
# engineering -> E64ParentN2xr -> lemmas -> math-work
metadata=here.parents[2]/'verification/session-n2xr/stock-run-48902593106/archive/lint.stdout'
source=here/'ParentCandidateV6.lean'
raw=source.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(trusted.read_bytes())=='177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f'
prior=json.loads(metadata.read_text())
assert prior['ok'] and prior['type']=='step'
assert sha(raw)=='304ac7ccc804ce317f865a99616f6e2b60156774395422b4fb9ccd524122d6b6'
tree=ast.parse(trusted.read_text())
strip=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='strip_comments')
def assigns(n,name):
 return isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets)
start=next(i for i,n in enumerate(tree.body) if assigns(n,'raw'))
stop=next(i for i,n in enumerate(tree.body) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Tuple) and any(isinstance(e,ast.Name) and e.id=='polarity' for e in t.elts) for t in n.targets))
step=next(n for n in ast.walk(tree) if isinstance(n,ast.If) and ast.dump(n.test)==ast.dump(ast.parse("ftype == 'step'",mode='eval').body))
module=ast.Module(body=[strip]+tree.body[start:stop]+step.body,type_ignores=[])
state={'path':str(source),'ftype':'step','pid':prior['problem'],'target':{'import':prior['imports'],'statement':prior['target']},'errors':[],'__file__':str(trusted),'os':os,'re':re,'Path':Path}
exec(compile(ast.fix_missing_locations(module),str(trusted),'exec'),state)
report={'session_id':'sess-20261211-2304-n2xr','candidate':source.name,'candidate_sha256':sha(raw),'candidate_bytes':len(raw),'size_cap':524288,'margin':524288-len(raw),'lexical_check':{'canonical_lint_sha256':sha(trusted.read_bytes()),'mode':'Unchanged canonical AST nodes: strip_comments, shared lexical/import/size/option rules and exact step-signature branch, with authenticated prior stock target metadata; full catalog/ancestry not reloaded.','source_target_metadata':str(metadata),'source_target_metadata_sha256':sha(metadata.read_bytes()),'full_catalog_validation':False,'errors':state['errors'],'ok':not state['errors']},'full_parent_verified':False}
print(json.dumps(report,indent=2))
raise SystemExit(bool(state['errors']))
