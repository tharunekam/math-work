"""Audit existing research-only compiler ZIPs (or extracted receipt directories).
Usage: python3 -I audit_receipts.py PATH... [--output INDEX.json]
The program never claims acceptance of the registered theorem. It verifies toolchain
and input identity, SHA256 manifest, compiler exit status and the exact dependency
report for every requested declaration before counting a run as successful.
"""
import argparse,hashlib,json,re,zipfile
from pathlib import Path
REPORT=re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
ALLOWED={'propext','Classical.choice','Quot.sound'}
def digest(b):return hashlib.sha256(b).hexdigest()
def audit(path):
 if path.is_dir():get=lambda n:(path/n).read_bytes()
 else:
  z=zipfile.ZipFile(path);get=z.read
 def J(n):return json.loads(get(n))
 manifest=get('SHA256SUMS').decode().splitlines()
 for row in manifest:
  sha,n=row.split(None,1);n=n.lstrip('* ')
  assert re.fullmatch('[0-9a-f]{64}',sha) and not Path(n).is_absolute() and '..' not in Path(n).parts
  assert digest(get(n))==sha,(path,n)
 r=J('probe-result.json');q=J('probe_request.json')
 assert r['target_id']==q['target_id']=='mo-361229'
 assert r['checker_commit']==q['checker_commit']=='2ca7d2f4845b4991546c3ccb44a2289b88c7e0a5'
 assert r['formal_commit']==q['formal_commit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
 assert r['source_sha256']==q['source_sha256']==digest(get('probe.lean'))
 assert r['mode']==q['mode']=='research_only' and not r['exact_target_acceptance']
 assert q['expected_prerequisite']['git_blob']=='0ec1853d52ffe5390d61cb3945f2c1a89d3907ef'
 assert any(z['git_blob']==q['expected_prerequisite']['git_blob'] for z in J('canonical-staged-modules.json'))
 a=J('research-lean.invocation.json')
 rows=[json.loads(l) for l in get('research-lean.stdout.log').splitlines() if l.strip()]
 errors=[row for row in rows if row.get('severity')=='error']
 requested=set(q['requested_helper_axiom_reports'])
 reports={}
 for row in rows:
  if row.get('severity')!='information':continue
  msg=row.get('data','');m=REPORT.fullmatch(msg.strip())
  if m:reports[m.group(1)]={a.strip() for a in m.group(2).split(',') if a.strip()}
  else:
   m=re.fullmatch(r"'([^']+)' does not depend on any axioms",msg.strip())
   if m:reports[m.group(1)]=set()
 passed=bool(r['compiler_success'])
 if passed:
  assert r['compiler_exit_code']==0 and not a['timed_out'] and not errors and not get('research-lean.stderr.log').strip()
  assert requested and requested<=set(reports),(path,requested-set(reports))
  assert all(s<=ALLOWED for s in reports.values()),(path,reports)
 return dict(run=int(r['github_run_id']),url='https://github.com/tharunekam/math-work/actions/runs/'+r['github_run_id'],
   source_commit=r['github_sha'],source_sha256=r['source_sha256'],verified_manifest_entries=len(manifest),
   compiler=r['lean_version'],compiler_exit=r['compiler_exit_code'],compiler_seconds=a['elapsed_seconds'],
   complete_research_check=passed,warning_count=sum(v.get('severity')=='warning' for v in rows),
   error_count=len(errors),declared_scope=q['purpose'],accepted_requested=sorted(requested) if passed else [],
   axiom_dependencies={n:sorted(reports[n]) for n in sorted(requested)} if passed else {})
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('paths',type=Path,nargs='+');p.add_argument('--output',type=Path)
 args=p.parse_args();checks=sorted(map(audit,args.paths),key=lambda x:x['run'])
 names=set(n for x in checks for n in x['accepted_requested'])
 out=dict(target='mo-361229',registered_solution_verified=False,registered_solution_submitted=False,
   exact_statement='statements/mo-361229.lean',checks=checks,unique_requested_helpers_with_successful_receipts=len(names),
   full_research_passes=sum(x['complete_research_check'] for x in checks))
 if args.output:args.output.write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v for k,v in out.items() if k!='checks'}))
if __name__=='__main__':main()
