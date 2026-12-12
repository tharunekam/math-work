"""Prepare the exact Case255 reader after observing its actual run bindings.

Session sess-20261211-2255-82f0. This generator is not an acceptance checker:
it performs only reviewed literal expansion and records its exact inverse.
It never executes the generated reader, downloads data, or mutates Git.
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
ROOT=REPO/'verification/e107-reduced-9538/session-82f0/canonical-packet/case255'
BASE=REPO/'verification/e107-reduced-9538/session-82f0/canonical-interface/independent-review/artifact-reader'
SESSION='sess-20261211-2255-82f0'
OLD_SHA='f500569e3b1fef745bebc6292f316b97b63418db857610f3af4903564fb30c75'
PINS={
    'source-check.py':'e9bea0a07764780b85854a32551d74aed32fd4b46ad42f35c4a94c93656931e6',
    'source-request.json':'ab75bda134a7c84eadb2f94734573efd190ff629e23cea8e2875e14f83810316',
    'source-workflow.yml':'4d7969dca631e29cb9a7fae72fe04e98136dfff6440a4762fa2f2b2e66156957',
    'formal-lakefile.toml':'738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c',
}
EXPANSION=[
    ('request["stages"][2]["module"]','request["stages"][3]["module"]',1),
    ('Exact canonical root, real child, and sample-21 leaf contracts.','Exact canonical root, quadrant, intermediate, and case255 leaf contracts.',1),
    ('e107-canonical-independent-artifact-audit-v1','e107-case255-independent-artifact-audit-v1',1),
    ('"canonical-stock-and-native"','"case255-stock-and-native"',1),
    ('e107-canonical-82f0','e107-packet-case255-82f0',2),
    ('e107-canonical-stock-native-v1','e107-case255-stock-native-v1',1),
    ('e107-canonical-stock-native-receipt-v1','e107-case255-stock-native-receipt-v1',1),
    ('Check real root child and leaf with both gates','Check the exact Case255 chain with both gates',1),
    ('["root", "child", "leaf"]','["root", "quadrant", "intermediate", "leaf"]',1),
    ('len(commands) == 11 and len({c["label"] for c in commands}) == 11','len(commands) == 14 and len({c["label"] for c in commands}) == 14',1),
    ('{"root", "child", "leaf"}','{"root", "quadrant", "intermediate", "leaf"}',1),
    ('stages[2]["module"]','stages[3]["module"]',1),
    ('len(audit["examples"]) == 3 and len(audit["axiom_names"]) == 7','len(audit["examples"]) == 4 and len(audit["axiom_names"]) == 8',1),
    ('len(set(audit["axiom_names"])) == 7','len(set(audit["axiom_names"])) == 8',1),
    ('["stock-root", "stock-child", "stock-leaf"]','["stock-root", "stock-quadrant", "stock-intermediate", "stock-leaf"]',1),
    ('len(messages) == 14, "Expected seven actual checks and seven axiom reports"','len(messages) == 16, "Expected eight actual checks and eight axiom reports"',1),
    ('Authenticated genuine canonical root/child/sample21 prototype acceptance','Authenticated genuine canonical root/quadrant/intermediate/case255 acceptance with other range premises explicit',1),
    ('stock_stages=3, strict_compiler_passes=4, independent_kernel_passes=4','stock_stages=4, strict_compiler_passes=5, independent_kernel_passes=5',1),
    ('exact_type_checks=3, public_axiom_reports=public_reports','exact_type_checks=4, public_axiom_reports=public_reports',1),
]

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--run',type=int,required=True)
    cli.add_argument('--job',type=int,required=True)
    cli.add_argument('--workflow',type=int,required=True)
    cli.add_argument('--head',required=True)
    cli.add_argument('--metadata',type=Path,required=True,
                     help='Directory containing original full run-initial.json and jobs-initial.json API objects.')
    args=cli.parse_args()
    assert args.run>0 and args.job>0 and args.workflow>0 and re.fullmatch(r'[0-9a-f]{40}',args.head)
    run=json.loads((args.metadata/'run-initial.json').read_bytes())
    jobs=json.loads((args.metadata/'jobs-initial.json').read_bytes())
    assert run['id']==args.run and run['head_sha']==args.head and run['run_attempt']==1
    assert run['workflow_id']==args.workflow and run['event']=='push'
    assert run['repository']['full_name']=='tharunekam/math-work'
    assert run['path']=='.github/workflows/e107-packet-case255-82f0.yml'
    assert jobs['total_count']==len(jobs['jobs'])==1
    job=jobs['jobs'][0]
    assert job['id']==args.job and job['run_id']==args.run and job['head_sha']==args.head
    assert job['name']=='case255-stock-and-native'
    out=ROOT/'independent-review/artifact-reader';out.mkdir(parents=True,exist_ok=True)
    sources=out/'sources';sources.mkdir(exist_ok=True)
    old=(BASE/'audit_artifact.py').read_bytes();assert fp(old)['sha256']==OLD_SHA
    bindings=[
        ('RUN = 48938750033',f'RUN = {args.run}',1),
        ('HEAD = "6e714464e24b10cc610fdd752cf16570c902bac6"',f'HEAD = "{args.head}"',1),
        ('WORKFLOW = 450765358',f'WORKFLOW = {args.workflow}',1),
        ('JOB = 150518332557',f'JOB = {args.job}',1),
        ('"source-check.py": "3351f5ba51b6b7b2e8c971f8f57578eafc78c96c2b10a51362ea026a34911747"',f'"source-check.py": "{PINS["source-check.py"]}"',1),
        ('"source-request.json": "473671400b87820154750531678bc2e333a513cd5df1ebf9167b561ddec4f9e7"',f'"source-request.json": "{PINS["source-request.json"]}"',1),
        ('"source-workflow.yml": "9d25854dd756b4c6aeb7b5c29bbe9aadd9784af45fab3bd257967a28eb992295"',f'"source-workflow.yml": "{PINS["source-workflow.yml"]}"',1),
    ]
    changes=EXPANSION+bindings
    new=old
    for a,b,n in changes:
        assert new.count(a.encode())==n,a
        new=new.replace(a.encode(),b.encode())
    inverse=new
    for a,b,n in reversed(changes):
        assert inverse.count(b.encode())==n,b
        inverse=inverse.replace(b.encode(),a.encode())
    assert inverse==old
    old_ast,new_ast=ast.parse(old),ast.parse(new)
    def sites(tree):return sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='need' for n in ast.walk(tree))
    assert sites(old_ast)==sites(new_ast)==100
    assert ast.dump(ast.parse(inverse))==ast.dump(old_ast)
    inputs={
        'source-check.py':'verification/e107-reduced-9538/session-82f0/canonical-packet/case255/gate/check.py',
        'source-request.json':'verification/e107-reduced-9538/session-82f0/canonical-packet/case255/gate/request.json',
        'source-workflow.yml':'.github/workflows/e107-packet-case255-82f0.yml',
    }
    for local,remote in inputs.items():
        b=subprocess.run(['git','show',args.head+':'+remote],cwd=REPO,
                         env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},capture_output=True,check=True).stdout
        assert fp(b)['sha256']==PINS[local]
        (sources/local).write_bytes(b)
    lake=(BASE/'sources/formal-lakefile.toml').read_bytes();assert fp(lake)['sha256']==PINS['formal-lakefile.toml']
    (sources/'formal-lakefile.toml').write_bytes(lake)
    (out/'audit_artifact.prototype.py').write_bytes(old)
    (out/'audit_artifact.py').write_bytes(new)
    (out/'prepare_artifact_reader.py').write_bytes(Path(__file__).read_bytes())
    for name in ('run-initial.json','jobs-initial.json'):
        (out/'metadata').mkdir(exist_ok=True)
        (out/'metadata'/name).write_bytes((args.metadata/name).read_bytes())
    diff=''.join(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),
                                    fromfile='audit_artifact.prototype.py',tofile='audit_artifact.py'))
    (out/'reader-expansion.diff').write_bytes(diff.encode())
    def row(p):return {'path':str(p.relative_to(out)),**fp(p.read_bytes())}
    report={'schema':'e107-case255-reader-expansion-review-packet-v1','session':SESSION,
        'observed_utc':datetime.now(timezone.utc).isoformat(),'status':'PENDING_ROOT_INDEPENDENT_REVIEW_NOT_EXECUTED',
        'prototype_reader':row(out/'audit_artifact.prototype.py'),'expanded_reader':row(out/'audit_artifact.py'),
        'actual_run':{'run_id':args.run,'job_id':args.job,'workflow_id':args.workflow,'head_sha':args.head,'attempt':1},
        'scope_expansion':[{'old':a,'new':b,'occurrences':n} for a,b,n in EXPANSION],
        'actual_bindings':[{'old':a,'new':b,'occurrences':n} for a,b,n in bindings],
        'inverse_exact_bytes_and_ast':True,'static_need_sites_before':100,'static_need_sites_after':100,
        'expected_counts':{'stock_stages':4,'strict_compiler_fresh_kernel_pairs':5,'commands':14,
                           'public_type_examples':4,'ordered_axiom_reports':8,'source_positioned_audit_messages':16},
        'unchanged':'All command/runtime/source/ZIP/object/sidecar/type/axiom provenance logic, fail-closed behavior and streaming-only object authentication remain the accepted prototype logic.',
        'native_source_controls_at_actual_head':[row(sources/n) for n in PINS],
        'reader_executed':False,'artifact_downloaded':False,'new_lean_execution':False,
        'case255_acceptance':False,'root_problem_proved':False,'all_990_canonical_leaves_proved':False,'publication_performed':False}
    (out/'reader-expansion.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    paths=[p for p in sorted(out.rglob('*')) if p.is_file() and p.name!='staging-manifest.json']
    manifest={'session':SESSION,'status':'CASE255_PRETERMINAL_READER_REVIEW','files':[row(p) for p in paths]}
    (out/'staging-manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'reader':row(out/'audit_artifact.py'),'expansion':row(out/'reader-expansion.json'),
                      'manifest':row(out/'staging-manifest.json'),'files':len(paths)},sort_keys=True))

if __name__=='__main__':main()
