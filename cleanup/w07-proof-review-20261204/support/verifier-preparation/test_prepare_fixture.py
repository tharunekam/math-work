"""Offline smoke test. The temporary repositories contain no real candidate or runtime."""
import os, subprocess, tempfile, pathlib, importlib.util, json, hashlib
from unittest.mock import patch
helper=pathlib.Path(__file__).parent/'research/math-fleet/workers/w07/verifier/check.py'
spec=importlib.util.spec_from_file_location('driver', helper)
driver=importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
def git(p,*args):
 return subprocess.check_output(['git','-C',str(p),*args],stderr=subprocess.DEVNULL).decode().strip()
def repo(p):
 p.mkdir();git(p,'init','-q');git(p,'config','user.name','fixture');git(p,'config','user.email','fixture@localhost')
def put(p,f,s):
 t=p/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_text(s)
def commit(p):
 git(p,'add','.');git(p,'commit','-qm','fixture');return git(p,'rev-parse','HEAD')
with tempfile.TemporaryDirectory() as td:
 base=pathlib.Path(td)
 driver.BASE=base
 driver.EVIDENCE,driver.CHECKER,driver.FC,driver.RESULTS=(base/p for p in ('evidence','checker','formal','results'))
 driver.RECEIPT=driver.RESULTS/'receipt.json'
 for p in [driver.EVIDENCE,driver.CHECKER,driver.FC]:repo(p)
 put(driver.FC,'lean-toolchain','leanprover/lean4:v4.33.1\n')
 put(driver.FC,'lake-manifest.json',json.dumps({'packages':[{'name':'mathlib','rev':driver.MATHLIB}]}))
 driver.FORMAL=commit(driver.FC)
 put(driver.CHECKER,'data/catalog.json',json.dumps({'meta':{'upstreamCommit':driver.FORMAL}}))
 put(driver.CHECKER,'tools/lint.py','print("{}")\n')
 put(driver.CHECKER,'tools/check.sh','exit 0\n')
 driver.UPSTREAM=commit(driver.CHECKER)
 p=driver.WORKER+'/runs/test-run/submission/proof.lean'
 raw='-- public source fixture\n'
 put(driver.EVIDENCE,p,raw);rev=commit(driver.EVIDENCE)
 req={'source_commit':rev,'target':'fixture.R1.H1','source_path':p,'sha256':hashlib.sha256(raw.encode()).hexdigest()}
 put(driver.EVIDENCE,driver.WORKER+'/verifier/request.json',json.dumps(req))
 event=commit(driver.EVIDENCE);git(driver.EVIDENCE,'remote','add','origin',str(driver.EVIDENCE))
 with patch.dict(os.environ,{'GITHUB_SHA':event,'GITHUB_RUN_ID':'1','GITHUB_RUN_ATTEMPT':'1'}):driver.prepare()
 got=json.loads(driver.RECEIPT.read_text());assert got['proof_sha256']==req['sha256'] and got['lint_exit']==0
 assert git(driver.CHECKER,'rev-parse','HEAD')==got['candidate_head']
 assert got['candidate_changed_paths']==['proofs/fixture.R1.H1.lean']
 for key,invalid in [('source_path',p.replace('test-run','../w06')),('source_path',p.replace('w07','w03')),('source_commit','main'),('target','../../evil'),('sha256','1')]:
  with patch.object(driver,'git',return_value=json.dumps(dict(req,**{key:invalid})).encode()):
   try:driver.request()
   except ValueError:pass
   else:raise AssertionError(key)
 print('verified prepare, candidate parent and single changed path, exact proof digest, lint exit and five invalid requests')
