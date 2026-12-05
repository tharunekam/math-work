"""Run the unchanged canonical checker on one exact source and its actual candidate ancestors."""
import hashlib,json,os,subprocess,sys,re,shutil,tarfile
from pathlib import Path
import runpy
HERE=Path(__file__).resolve().parent
C=runpy.run_path(str(HERE/'driver.py'))
require=C['require'];identity=C['identity'];write_json=C['write_json'];invoke=C['invoke'];git=C['git']
request=json.loads((HERE/'matrix.json').read_text())
def main():
 item=request['cases'][sys.argv[1]]
 evidence=HERE.parents[4]; checker=Path('checker').resolve();formal=Path('formal').resolve();results=Path('results').resolve();results.mkdir(exist_ok=True)
 candidates=evidence/'research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/reduction-candidate'
 env={k:v for k,v in os.environ.items() if not k.startswith(('GH_','GITHUB_','ACTIONS_','OMA_')) and k not in ('GIT_ASKPASS','SSH_ASKPASS')}
 require(git(evidence,'rev-parse','HEAD')==os.environ['GITHUB_SHA'],'incorrect research revision')
 require(git(checker,'rev-parse','HEAD')==request['checker'],'incorrect checker revision')
 require(git(formal,'rev-parse','HEAD')==C['FORMAL_COMMIT'],'incorrect formal-conjectures revision')
 tools_before=[C['canonical_identity'](checker,p) for p in C['TRUSTED_PATHS']]
 write_json(results/'stock-checker.json',tools_before)
 raw_statement=checker/'statements/mo-361229.lean'
 require(identity(raw_statement)['git_blob']==request['statement_blob'],'original statement mismatch')
 write_json(results/'statement.json',identity(raw_statement))
 shutil.copyfile(raw_statement,results/'statement.lean')
 for name,pin in item['files'].items():
  require(re.fullmatch(r'(?:proofs|reductions)/mo-361229(?:\.(?:R[0-9]+|H[1-4]))+\.lean',name),'invalid registered path')
  source=candidates/pin['source'];require(identity(source)['sha256']==pin['sha256'],'candidate changed: '+name)
  dst=checker/name; dst.parent.mkdir(exist_ok=True);shutil.copyfile(source,dst)
  arc=results/'inputs'/name;arc.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,arc)
 write_json(results/'case.json',item|{'research_commit':git(evidence,'rev-parse','HEAD'),'checker_commit':request['checker'],'github_run_id':os.environ.get('GITHUB_RUN_ID')})
 target=item['target'];lint_cmd=['python3','-I','tools/lint.py',target,'data/catalog.json']
 require(invoke(lint_cmd,checker,results,'stock-lint',env,120)==0,'stock lint rejected submission')
 lint=json.loads((results/'stock-lint.stdout.log').read_text());require(lint['ok'] and lint['file']==target,'stock target mismatch')
 require(invoke(['lake','exe','cache','get'],formal,results,'cache',env,1200)==0,'package cache unavailable')
 # Lake's binary cache can omit disposable hash sidecars. Build the trusted
 # root import before freezing package trees; no candidate source is in this build.
 (formal/'OMAStatements').mkdir(exist_ok=True)
 lakefile=formal/'lakefile.toml'
 with lakefile.open('a') as f:
  f.write('\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
 require(invoke(['lean','--run',str(checker/'tools/oma_stage.lean'),str(checker),'OMAStatements.S_mo_361229','--git'],formal,results,'trusted-root-staging',env,120)==0,'trusted root staging failed')
 require(invoke(['lake','build','OMAStatements.S_mo_361229'],formal,results,'trusted-root-build',env,1200)==0,'trusted root import failed')
 before=C['runtime_snapshot'](formal);write_json(results/'runtime.json',before)
 ver=subprocess.check_output(['lean','--version'],cwd=formal,env=env,text=True).strip();require(C['LEAN_COMMIT'] in ver and '4.33.1' in ver,'Lean revision mismatch')
 lean=Path(subprocess.check_output(['lean','--print-prefix'],cwd=formal,env=env,text=True).strip());write_json(results/'compiler.json',{'version':ver,'executable':identity(lean/'bin/lean')})
 temp=Path(os.environ['RUNNER_TEMP'])/'w29-stock';root=temp/'root';root.mkdir(parents=True)
 for n in ['usr','etc','tmp','out','checker','formal']:(root/n).mkdir()
 for n in ['bin','lib','lib64','sbin']:(root/n).symlink_to('usr/'+n)
 archive=temp/'rootfs.tar'
 with tarfile.open(archive,'w') as f:f.add(root,arcname='.')
 tag='w29-stock-check:local';require(invoke(['docker','import',str(archive),tag],checker,results,'stock-image',env,90)==0,'container image creation failed')
 args=['docker','run','--rm','--network','none','--read-only','--cap-drop','ALL','--security-opt','no-new-privileges','--pids-limit','512','--memory','6g','--memory-swap','6g','--user',str(os.getuid())+':'+str(os.getgid()),'--tmpfs','/tmp:rw,nosuid,size=1g,mode=1777','-v','/usr:/usr:ro','-v','/etc/ld.so.cache:/etc/ld.so.cache:ro','-v',str(lean)+':'+str(lean)+':ro','-v',str(checker)+':/checker:ro','-v',str(formal)+':'+str(formal)+':rw','-v',str(formal/'.lake/packages')+':'+str(formal/'.lake/packages')+':ro','-v',str(results)+':/out:rw','-e','LANG=C.UTF-8','-e','HOME=/tmp','-e','PATH='+str(lean/'bin')+':/usr/bin:/bin','-e','OMA_FC='+str(formal),'-w','/checker',tag,'bash','tools/check.sh',target,'/out/verdict.json']
 rc=invoke(args,checker,results,'canonical-check',env,3300)
 require(tools_before==[C['canonical_identity'](checker,p) for p in C['TRUSTED_PATHS']],'checker changed')
 require(before==C['runtime_snapshot'](formal),'runtime changed')
 verdict=json.loads((results/'verdict.json').read_text());require(rc==0 and verdict.get('verdict')=='accepted','genuine checker verdict: '+str(verdict.get('reason')))
 require(verdict['theorem']==lint['theorem'] and verdict['file']==target,'canonical theorem changed')
 axioms=C['audited_axioms'](verdict,lint['theorem'])
 write_json(results/'acceptance.json',dict(path=target,sha256=item['files'][target]['sha256'],axioms=axioms,official_checker_exit=rc,checker_commit=request['checker'],research_ancestry=sorted(set(item['files'])-{target}),upstream_merged=False))
if __name__=='__main__':
 main()
