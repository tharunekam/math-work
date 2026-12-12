"""Prepare a binding-only Case373 reader, sess-20261211-2255-82f0.

Requires a genuine completed Case255 audit and actual Case373 API identities.
This generator never executes the reader or Lean, downloads artifacts, or
mutates Git. The accepted four-stage validation logic stays byte-identical.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import ast
import difflib
import hashlib
import json
import os
import re
import subprocess

REPO=Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
PACKET=REPO/'verification/e107-reduced-9538/session-82f0/canonical-packet'
ROOT=PACKET/'case373'
BASE=PACKET/'case255/independent-review/artifact-reader'
SESSION='sess-20261211-2255-82f0'
OLD_SHA='618dd3444b5edf762cd26a5e520ce1e8affb6c35d84843fa0a52080416685907'
PINS={
    'source-check.py':'40d18071547cd1cf5dd71e2107dda8015dfd65e9f750f21d62ae901dd120003a',
    'source-request.json':'65309ae382eef5a95a51cda268aa56441247b023c744217fe795bea60a732795',
    'source-workflow.yml':'84a72851bb8b2871153a729846e1bf68f495c1a5a3e2a6ae2ec903af0436bbc5',
    'formal-lakefile.toml':'738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c',
}

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for n in ('run','job','workflow'):cli.add_argument('--'+n,type=int,required=True)
    cli.add_argument('--head',required=True)
    cli.add_argument('--metadata',type=Path,required=True)
    cli.add_argument('--case255-audit',type=Path,required=True)
    args=cli.parse_args()
    assert min(args.run,args.job,args.workflow)>0 and re.fullmatch(r'[0-9a-f]{40}',args.head)
    prior=json.loads(args.case255_audit.read_bytes())
    assert prior['run_id']==48941261611 and prior['head_sha']=='e18f03d7f0dd441784fff76e864e0a0c4126fc1f'
    assert prior['complete'] is True and prior['failure'] is None and prior['auditor_sha256']==OLD_SHA
    assert prior['stock_stages']==4 and prior['strict_compiler_passes']==prior['independent_kernel_passes']==5
    assert prior['exact_type_checks']==4 and len(prior['public_axiom_reports'])==8
    run=json.loads((args.metadata/'run-initial.json').read_bytes())
    jobs=json.loads((args.metadata/'jobs-initial.json').read_bytes())
    assert run['id']==args.run and run['run_attempt']==1 and run['head_sha']==args.head
    assert run['workflow_id']==args.workflow and run['event']=='push'
    assert run['repository']['full_name']=='tharunekam/math-work'
    assert run['path']=='.github/workflows/e107-packet-case373-82f0.yml'
    assert jobs['total_count']==len(jobs['jobs'])==1
    job=jobs['jobs'][0]
    assert job['id']==args.job and job['run_id']==args.run and job['head_sha']==args.head
    assert job['name']=='case373-stock-and-native'
    old=(BASE/'audit_artifact.py').read_bytes();assert fp(old)['sha256']==OLD_SHA
    changes=[
        ('case255','case373',old.count(b'case255')),
        ('Case255','Case373',old.count(b'Case255')),
        ('RUN = 48941261611',f'RUN = {args.run}',1),
        ('HEAD = "e18f03d7f0dd441784fff76e864e0a0c4126fc1f"',f'HEAD = "{args.head}"',1),
        ('WORKFLOW = 450785406',f'WORKFLOW = {args.workflow}',1),
        ('JOB = 150526537878',f'JOB = {args.job}',1),
        ('"source-check.py": "e9bea0a07764780b85854a32551d74aed32fd4b46ad42f35c4a94c93656931e6"',f'"source-check.py": "{PINS["source-check.py"]}"',1),
        ('"source-request.json": "ab75bda134a7c84eadb2f94734573efd190ff629e23cea8e2875e14f83810316"',f'"source-request.json": "{PINS["source-request.json"]}"',1),
        ('"source-workflow.yml": "4d7969dca631e29cb9a7fae72fe04e98136dfff6440a4762fa2f2b2e66156957"',f'"source-workflow.yml": "{PINS["source-workflow.yml"]}"',1),
    ]
    assert changes[0][2]>0 and changes[1][2]>0
    new=old
    for a,b,n in changes:
        assert new.count(a.encode())==n,a
        new=new.replace(a.encode(),b.encode())
    inverse=new
    for a,b,n in reversed(changes):
        assert inverse.count(b.encode())==n,b
        inverse=inverse.replace(b.encode(),a.encode())
    assert inverse==old
    def need_sites(tree):return sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='need' for n in ast.walk(tree))
    assert need_sites(ast.parse(old))==need_sites(ast.parse(new))==100
    assert ast.dump(ast.parse(inverse))==ast.dump(ast.parse(old))
    out=ROOT/'independent-review/artifact-reader';out.mkdir(parents=True,exist_ok=True)
    sources=out/'sources';sources.mkdir(exist_ok=True)
    remote={
        'source-check.py':'verification/e107-reduced-9538/session-82f0/canonical-packet/case373/gate/check.py',
        'source-request.json':'verification/e107-reduced-9538/session-82f0/canonical-packet/case373/gate/request.json',
        'source-workflow.yml':'.github/workflows/e107-packet-case373-82f0.yml',
    }
    for local,path in remote.items():
        b=subprocess.run(['git','show',args.head+':'+path],cwd=REPO,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},capture_output=True,check=True).stdout
        assert fp(b)['sha256']==PINS[local];(sources/local).write_bytes(b)
    b=(BASE/'sources/formal-lakefile.toml').read_bytes();assert fp(b)['sha256']==PINS['formal-lakefile.toml']
    (sources/'formal-lakefile.toml').write_bytes(b)
    (out/'audit_artifact.case255.py').write_bytes(old);(out/'audit_artifact.py').write_bytes(new)
    (out/'prepare_artifact_reader.py').write_bytes(Path(__file__).read_bytes())
    (out/'metadata').mkdir(exist_ok=True)
    for name in ('run-initial.json','jobs-initial.json'):(out/'metadata'/name).write_bytes((args.metadata/name).read_bytes())
    diff=''.join(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),fromfile='audit_artifact.case255.py',tofile='audit_artifact.py'))
    (out/'reader-adaptation.diff').write_bytes(diff.encode())
    def row(p):return {'path':str(p.relative_to(out)),**fp(p.read_bytes())}
    report={'schema':'e107-case373-binding-only-reader-review-packet-v1','session':SESSION,
        'observed_utc':datetime.now(timezone.utc).isoformat(),'status':'PENDING_ROOT_INDEPENDENT_REVIEW_NOT_EXECUTED',
        'previous_reader':row(out/'audit_artifact.case255.py'),'bound_reader':row(out/'audit_artifact.py'),
        'actual_run':{'run_id':args.run,'job_id':args.job,'workflow_id':args.workflow,'head_sha':args.head,'attempt':1},
        'substitutions':[{'old':a,'new':b,'occurrences':n} for a,b,n in changes],
        'exact_inverse_bytes_and_ast':True,'static_need_sites_before':100,'static_need_sites_after':100,
        'unchanged_counts':{'stock_stages':4,'strict_compiler_fresh_kernel_pairs':5,'public_type_examples':4,
                            'named_axiom_reports':8,'source_positioned_audit_messages':16,'raw_commands':14},
        'prior_case255_audit':fp(args.case255_audit.read_bytes()),
        'native_actual_head_controls':[row(sources/n) for n in PINS],
        'reader_executed':False,'artifact_downloaded':False,'new_lean_execution':False,
        'case373_acceptance':False,'all_990_canonical_leaves_proved':False,'root_problem_proved':False,'publication_performed':False}
    (out/'reader-adaptation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    paths=[p for p in sorted(out.rglob('*')) if p.is_file() and p.name!='staging-manifest.json']
    manifest={'session':SESSION,'status':'CASE373_PRETERMINAL_READER_REVIEW','files':[row(p) for p in paths]}
    (out/'staging-manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'reader':row(out/'audit_artifact.py'),'adaptation':row(out/'reader-adaptation.json'),
                      'manifest':row(out/'staging-manifest.json'),'file_count':len(paths)},sort_keys=True))

if __name__=='__main__':main()
