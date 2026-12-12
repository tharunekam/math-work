#!/usr/bin/env python3
"""Check the exact pushed E132 fork commit with the reviewed stock gates.

Session sess-20261211-2244-a0bd. No source copy, replacement commit, checker
edit, changed resource limit, or hypothesis edit is permitted by this driver.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

PACKET = Path(__file__).resolve().parent
DRIVER_SHA256 = '4718cf4bd0e7570ebdb92967d9fc28c7abffe940b7449c8508d4ce302cbcc09a'
TARGET = 'proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean'
SOURCE_SHA256 = '8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4'
SOURCE_BLOB = '249a58f695b9c69d6eed1fd3586c9039530340c5'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

assert digest(PACKET/'check.py') == DRIVER_SHA256
request = json.loads((PACKET/'fork-request.json').read_text())
assert request['session_id'] == 'sess-20261211-2244-a0bd'
assert request['fork_repository'] == 'tharunekam/open-math-agents'
assert request['target_path'] == TARGET and request['source_sha256'] == SOURCE_SHA256
assert request['source_git_blob'] == SOURCE_BLOB and request['source_bytes'] == 440657
for field in ['canonical_commit','fork_commit']:
    assert re.fullmatch('[0-9a-f]{40}', request[field])
initial_path = PACKET/request['initial_authentication_path']
assert initial_path.resolve().is_relative_to(PACKET)
assert digest(initial_path) == request['initial_authentication_sha256']
initial = json.loads(initial_path.read_text())
assert initial['run_id'] == 48915539417 and initial['job_id'] == 150441461950
assert initial['workflow_head'] == 'bb8f7e83983535f58dc85751186a24a5347534ff'
assert initial['source_sha256'] == SOURCE_SHA256 and initial['source_bytes'] == 440657
assert initial['accepted'] and initial['stock_accepted'] and initial['standalone_clean']
assert initial['stock_verdict'] == 'accepted' and initial['stock_exit'] == 0
spec = importlib.util.spec_from_file_location('reviewed_initial_driver', PACKET/'check.py')
stock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock)
stock.CANONICAL = request['canonical_commit']
# Current canonical tools tree differs only in merger_takeover; stock proof checker bytes are unchanged.
stock.EXPECTED_TOOLS_TREE = 'a5c506804bdf1b324f0661b44ec58f93eab1952b'
stock.CANDIDATES = [{
    'name':'eight', 'source_commit':request['fork_commit'], 'source_checkout':'checker',
    'source_path':TARGET, 'target_path':TARGET, 'sha256':SOURCE_SHA256,
    'standalone':'OMAStandaloneEightA0bd.lean',
}]


def prepare():
    checker, results = stock.CHECKER, stock.RESULTS
    results.mkdir(parents=True,exist_ok=True)
    assert stock.git(checker,'rev-parse','HEAD') == request['fork_commit']
    assert stock.git(checker,'show','-s','--format=%P','HEAD') == request['canonical_commit']
    assert stock.git(checker,'diff','--name-status',request['canonical_commit'],'HEAD') == 'A\t'+TARGET
    assert stock.git(checker,'status','--porcelain','--untracked-files=all') == ''
    assert stock.git(stock.WORKSPACE/'evidence','rev-parse','HEAD') == os.environ['GITHUB_SHA']
    assert stock.git(checker,'rev-parse','HEAD:tools') == stock.EXPECTED_TOOLS_TREE
    assert stock.git(checker,'rev-parse',request['canonical_commit']+':tools') == stock.EXPECTED_TOOLS_TREE
    assert stock.git(checker,'rev-parse','HEAD:data/catalog.json') == stock.EXPECTED_CATALOG_BLOB
    assert stock.git(checker,'rev-parse','HEAD:'+TARGET) == SOURCE_BLOB
    for path, expected in stock.EXPECTED_PARENTS.items():
        assert stock.git(checker,'rev-parse','HEAD:'+path) == expected,path
    assert subprocess.run(['git','cat-file','-e',request['canonical_commit']+':'+TARGET],
        cwd=checker,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode != 0
    # Materialize the already committed source from the authenticated fork HEAD.
    subprocess.run(['git','restore','--source=HEAD','--ignore-skip-worktree-bits','--worktree','--',TARGET],cwd=checker,check=True)
    source = checker/TARGET
    assert digest(source) == SOURCE_SHA256 and source.stat().st_size == 440657
    archive = results/'eight'/TARGET
    archive.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source,archive)
    prerequisites = subprocess.check_output(['python3','-I','tools/proof_checkout.py','--prerequisites',TARGET],cwd=checker,text=True).splitlines()
    present = []
    for path in prerequisites:
        exists = subprocess.run(['git','cat-file','-e','HEAD:'+path],cwd=checker,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        if exists.returncode == 0:
            subprocess.run(['git','restore','--source=HEAD','--ignore-skip-worktree-bits','--worktree','--',path],cwd=checker,check=True)
            present.append({'path':path,'git_blob':stock.git(checker,'rev-parse','HEAD:'+path)})
    assert {x['path']:x['git_blob'] for x in present} == stock.EXPECTED_PARENTS
    lint = stock.captured(['python3','-I','tools/lint.py',TARGET,'data/catalog.json'],checker,results/'eight','lint')
    assert lint['exit_status'] == 0
    assert not json.loads((results/'eight/lint.stdout').read_text()).get('errors')
    assert json.loads((checker/'data/catalog.json').read_text())['meta']['upstreamCommit'] == stock.FORMAL
    assert stock.git(checker,'status','--porcelain','--untracked-files=all') == ''
    assert stock.git(checker,'rev-parse','HEAD') == request['fork_commit']
    source_receipt = {
        'recorded_at':stock.timestamp(),'workflow_commit':os.environ['GITHUB_SHA'],
        'canonical_commit':request['canonical_commit'],'formal_commit':stock.FORMAL,
        'fork_repository':request['fork_repository'],'checked_git_commit':request['fork_commit'],
        'clean_candidate_commit':request['fork_commit'],'clean_candidate_parent':request['canonical_commit'],
        'candidate_creation':'None; authenticated already-pushed one-file fork commit is checked unchanged.',
        'tools_tree':stock.EXPECTED_TOOLS_TREE,'canonical_parent_blobs':stock.EXPECTED_PARENTS,
        'initial_authentication_sha256':request['initial_authentication_sha256'],
        'fork_request_sha256':digest(PACKET/'fork-request.json'),
        'candidates':[{**stock.CANDIDATES[0],'bytes':source.stat().st_size,'git_blob':SOURCE_BLOB,'prerequisites':present}],
        'checker_files':{path:{'sha256':digest(checker/path),'git_blob':stock.git(checker,'rev-parse','HEAD:'+path)} for path in ['tools/check.sh','tools/lint.py','tools/proof_checkout.py','data/catalog.json']},
    }
    stock.write_json(results/'sources.json',source_receipt)
    print(json.dumps(source_receipt),flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('phase',choices=['prepare','environment','verify'])
    args = parser.parse_args()
    if args.phase == 'prepare':
        prepare()
    elif args.phase == 'environment':
        stock.verify_environment()
    else:
        assert stock.git(stock.CHECKER,'rev-parse','HEAD') == request['fork_commit']
        assert stock.git(stock.CHECKER,'status','--porcelain','--untracked-files=all') == ''
        if not stock.verify('eight'):
            return 1
        assert stock.git(stock.CHECKER,'rev-parse','HEAD') == request['fork_commit']
        assert stock.git(stock.CHECKER,'status','--porcelain','--untracked-files=all') == ''
    return 0

if __name__ == '__main__':
    sys.exit(main())
