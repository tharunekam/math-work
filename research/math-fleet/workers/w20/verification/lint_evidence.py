"""Run and preserve canonical lint independently of a long kernel process."""
import hashlib,importlib.util,json,os,pathlib,sys
P=pathlib.Path
packet,checker,d=map(lambda x:P(x).resolve(),sys.argv[1:4]);d.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('official_harness',packet/'driver.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);req=m.request_at(packet)
m.require(m.git(checker,'rev-parse','HEAD')==req['checker_commit'],'checker mismatch')
m.require(m.git(packet,'rev-parse','HEAD')==os.environ['GITHUB_SHA'],'worker checkout mismatch')
m.stage_inputs(checker,packet,req,d)
args=['python3','-I','tools/lint.py',req['expected_lint']['file'],'data/catalog.json']
env={k:v for k,v in os.environ.items() if not k.startswith(('OMA_','GH_','GITHUB_','ACTIONS_')) and k not in ('GIT_ASKPASS','SSH_ASKPASS')}
rc=m.invoke(args,checker,d,'lint',env,120)
lint=json.loads((d/'lint.stdout.log').read_text())
meta={'mode':'official_lint_only','kernel_verified':False,'action_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'checker_head':req['checker_commit'],'proof_sha256':req['proof_sha256'],'prerequisite_inventory':req['prerequisites'],'invocation':json.loads((d/'lint.invocation.json').read_text()),'lint':lint,'canonical_linter':m.canonical_identity(checker,'tools/lint.py')}
m.write_json(d/'standalone-lint.json',meta)
print('W20_STANDALONE_LINT '+json.dumps(meta,separators=(',',':')),flush=True)
m.require(rc==0,'canonical linter did not exit zero');m.inspect_lint(lint,req['expected_lint'])
