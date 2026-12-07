#!/usr/bin/env python3
import hashlib, importlib.util, json, os, pathlib, subprocess, sys
P=pathlib.Path
root=P(__file__).resolve().parent
checker=root/'fleet-research/research/math-fleet/workers/w868/ci/hosted_modules.py'
spec=importlib.util.spec_from_file_location('strict',checker)
strict=importlib.util.module_from_spec(spec);spec.loader.exec_module(strict)
plan=json.loads((root/'native-host-nineteen-manifest.json').read_text())
project=root/'native-host-nineteen-project'
out=root/'native-host-nineteen-direct-receipts';out.mkdir(exist_ok=True)
objects=out/'objects';(objects/'W868Draft').mkdir(parents=True,exist_ok=True)
lean=root/'w868-native-4331/toolchain/bin/lean'
env=os.environ.copy();env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=str(objects)
sha=lambda b: hashlib.sha256(b).hexdigest()
def write(path,z):path.write_text(json.dumps(z,indent=2)+'\n')
pinned=plan['compiler_commit']
version=subprocess.check_output([lean,'--version'],text=True).strip()
githash=subprocess.check_output([lean,'--githash'],text=True).strip()
assert '4.33.1' in version and githash==pinned==strict.COMPILER_COMMIT, (version,githash)
rows={r['module'].split('.')[-1]:r for r in plan['modules']};records=[]
for short in ['FoldRefutation','NonfoldData','NineteenFaceWitness','NineteenCoverData','NineteenCover']:
 r=rows[short];name=r['module'];path=project/('W868Draft/'+short+'.lean');data=path.read_bytes()
 meta=strict.source_metadata(data);assert sha(data)==r['sha256'] and meta['expected_declarations']==r['expected_declarations']
 old=subprocess.check_output(['git','show',r['source_commit']+':'+r['repository_path']],cwd=root/'fleet-research')
 assert old==data
 dest=objects/('W868Draft/'+short+'.olean')
 cmd=[str(lean),*strict.LEAN_FLAGS,'-o',str(dest),str(path.relative_to(project))]
 print('BEGIN',short,flush=True)
 so=out/(short+'.stdout');rec=strict.run_command(cmd,project,env,so);t=so.read_text()
 ax,fail=strict.audit_stdout(t,r['expected_declarations'])
 if rec['exit_code']!=0:fail.append('nonzero compiler exit')
 artifacts={}
 if dest.is_file():
  for ext in ['.olean','.olean.private','.olean.server','.ir']:
   p=dest.with_suffix(ext)
   if p.is_file():artifacts[ext]={'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
 else:fail.append('compiler object missing')
 rr={'module':name,'source':r,'source_identical':sha(path.read_bytes())==r['sha256'],'compiler_version':version,'compiler_commit':githash,'command':cmd,'cwd':str(project),'lean_path':str(objects),'execution':rec,'stdout_sha256':sha(so.read_bytes()),'axioms':ax,'failures':fail,'compiled_artifacts':artifacts,'passed':not fail}
 write(out/(short+'.json'),rr);records.append(rr)
 print('END',short,'PASS' if not fail else 'FAIL',rec['elapsed_seconds'],len(ax),'|',t[:130] if fail else '',flush=True)
summary={'source_commit':plan['modules'][0]['source_commit'],'compiler_version':version,'compiler_commit':githash,'checker_sha256':sha(checker.read_bytes()),'manifest_sha256':sha((root/'native-host-nineteen-manifest.json').read_bytes()),'source_modules':len(records),'expected_reports':sum(len(v['source']['expected_declarations']) for v in records),'actual_reports':sum(len(v['axioms']) for v in records),'passed':all(v['passed'] for v in records),'modules':{v['module']:{'passed':v['passed'],'source_sha256':v['source']['sha256'],'stdout_sha256':v['stdout_sha256']} for v in records}};write(out/'summary.json',summary);sys.exit(0 if summary['passed'] else 1)
