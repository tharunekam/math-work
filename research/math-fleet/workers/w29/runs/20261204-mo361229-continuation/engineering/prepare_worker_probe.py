"""Rebuild one existing w29 canonical-import CI lane in a clean math-work checkout.
Use a feature checkout of research/math-fleet/w29. Review git diff and commit/push a
substantive change normally. This command never edits the registered statement,
the fleet registry, a ref, a PR, or any other worker. The exact input from each past
run remains in checks/ and the per-run compiler ZIP and can be audited separately.
"""
import argparse,hashlib,json,re
from pathlib import Path
def run():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('lane')
 p.add_argument('--repo',type=Path,default=Path.cwd())
 p.add_argument('--modules',type=Path,help='optional directory of explicit revised Lean modules')
 a=p.parse_args();name=a.lane
 if not re.fullmatch('[a-z][a-z0-9-]+',name):raise SystemExit('Invalid lane name')
 if name in {'zero-dimension','finite-source'}:raise SystemExit('This lane uses its intentionally independent single-file packet; edit the packet directly.')
 repo=a.repo.resolve()
 w=repo/'research/math-fleet/workers/w29';state=json.loads((w/'STATE.json').read_text())
 if state['active_target']!='mo-361229':raise SystemExit('A different target owns worker w29')
 r=repo/state['current_run_path'];c=r/'checks'/name;pck=w/('verification-'+name)
 sp=json.loads((c/'probe-spec.json').read_text());q=json.loads((pck/'probe_request.json').read_text())
 prefix=(w/'verification/probe.lean').read_text().split('namespace ProfiniteDomain.ArithmeticInvariants\n')[0]
 if not prefix.startswith('import OMAStatements.S_mo_361229') or '#print axioms' in prefix:raise SystemExit('Canonical dependency prefix mismatch')
 modules=(a.modules or r/'lean').resolve(); chunks=[prefix]
 for n in sp['modules']:
  if Path(n).name!=n or not re.fullmatch('[A-Za-z0-9_]+[.]lean',n):raise SystemExit('Use explicit flat module names')
  s=(modules/n).read_text()
  chunks.append('\n'.join(l for l in s.splitlines() if not re.match(r'^(module$|(?:public )?import |@\[expose\] public section$|#print axioms )',l))+'\n')
 for t in sp['theorems']:
  if not re.fullmatch('[A-Za-z_][A-Za-z0-9_.]*',t):raise SystemExit('Invalid theorem identifier')
  chunks.append('#print axioms '+t+'\n')
 source='\n'.join(chunks)
 if re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom)\b',source):raise SystemExit('Disallowed placeholder/declaration in research source')
 q.update(source_sha256=hashlib.sha256(source.encode()).hexdigest(),purpose=sp['purpose'],requested_helper_axiom_reports=sp['theorems'])
 print('target:',q['target_id'],'lane:',name,'candidate SHA256:',q['source_sha256'])
 for path in (pck/'probe.lean',c/'probe.lean'):path.write_text(source)
 for path in (pck/'probe_request.json',c/'request.json'):path.write_text(json.dumps(q,indent=2)+'\n')
if __name__=='__main__':run()
