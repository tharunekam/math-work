#!/usr/bin/env python3
"""Authenticate the exact E132 pushed-fork replay artifact, not just workflow color.

Session sess-20261211-2244-a0bd. Inputs are raw GitHub API metadata and the
materialized artifact ZIP. This verifier makes no Lean or remote mutations.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile
from datetime import datetime, timezone

RUN = 48917469801
JOB = 150447973988
HEAD = '79c0ef253480d37a8ec617fa598899f887dc85ca'
FORK = '27cfc8fdd6871a9254aa6672cfe2c5950def2aa1'
BASE = '294197a77e1bd430e6339830195952a35973009b'
FC = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
TARGET = 'proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean'
TYPE = 'OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1'
SOURCE = '8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4'
TOOLS = 'a5c506804bdf1b324f0661b44ec58f93eab1952b'
PARENTS = {
    'statements/erdos-132.lean': 'dbd51d6176978b2a6a89be618e5deb0843295f57',
    'reductions/erdos-132.R1.lean': '8251006dc208f183f4ee1af91a1d641a5fd0da69',
    'reductions/erdos-132.R1.H1.R2.lean': 'bd8bbdf936d1e6819e773c36101c3e125abc8c51',
    'reductions/erdos-132.R1.H1.R2.H3.R1.lean': 'dcb857e7d2bb042f3e41eaedafb8da229c365f13',
    'reductions/erdos-132.R1.H1.R2.H3.R1.H2.R1.lean': '3ff84e9a77879fa732bfddf3bf86957cd0c22929',
}
FILES = {
    'tools/check.sh': '84414348e06261a37e47ac0973cc387e8e8ec182',
    'tools/lint.py': '1de1860775096b64aa201a05483e73a5b8309d61',
    'tools/proof_checkout.py': 'a76434322d636a059bee6892d474ebcd23d03242',
    'data/catalog.json': '9c9b1d20803851094031450fef9edfa7c1ff393a',
}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read_json(path):
    return json.loads(path.read_text())

def main(root):
    run = read_json(root / 'github-run.json')
    job = read_json(root / 'github-job.json')
    artifact = read_json(root / 'github-artifact.json')
    assert run['id'] == RUN and run['head_sha'] == HEAD and run['run_attempt'] == 1
    assert run['repository']['full_name'] == 'tharunekam/math-work'
    assert job['id'] == JOB and job['run_id'] == RUN
    assert artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == HEAD
    assert artifact['name'] == f'erdos132-eight-fork-stock-a0bd-{RUN}'
    archive = (root / 'artifact.zip').read_bytes()
    assert artifact['digest'] == 'sha256:' + digest(archive)
    assert len(archive) == artifact['size_in_bytes']
    raw = root / 'raw'
    raw.mkdir(exist_ok=True)
    with zipfile.ZipFile(root / 'artifact.zip') as z:
        assert sum(i.file_size for i in z.infolist()) < 50_000_000
        for i in z.infolist():
            p = PurePosixPath(i.filename)
            assert not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename
        assert z.testzip() is None
        z.extractall(raw)
    source = read_json(raw / 'sources.json')
    env = read_json(raw / 'environment.json')
    summary = read_json(raw / 'summary.json')
    result = read_json(raw / 'eight/summary.json')
    verdict = read_json(raw / 'eight/verdict.json')
    official = read_json(raw / 'eight/official.command.json')
    attempts = read_json(raw / 'eight/official-attempts.json')
    for obj in [source, env, summary, result]:
        assert obj['workflow_commit'] == HEAD
    for obj in [source, summary, result]:
        assert obj['canonical_commit'] == BASE
    assert source['clean_candidate_parent'] == BASE
    assert source['clean_candidate_commit'] == source['checked_git_commit'] == FORK
    assert source['fork_repository'] == 'tharunekam/open-math-agents'
    assert source['fork_request_sha256'] == '4572760d562dfbbe1161714b2b71c407ed877b2af3ed0fa48b3793b8a2905130'
    assert source['initial_authentication_sha256'] == '9290ecd8650210e8269d4e668b2e94a170154d7c2884c87b7795bdf1db4ea81d'
    assert source['formal_commit'] == env['formal_commit'] == FC
    assert source['tools_tree'] == TOOLS and source['canonical_parent_blobs'] == PARENTS
    assert {p: x['git_blob'] for p,x in source['checker_files'].items()} == FILES
    assert env['manifest_sha256'] == 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
    assert '4.33.1' in env['lean_version'] and LEAN in env['lean_version']
    assert {x['name']:x['commit'] for x in env['packages']}['mathlib'] == MATHLIB
    assert summary['environment'] == env
    assert summary['candidates'] == [result]
    assert len(source['candidates']) == 1
    c = source['candidates'][0]
    assert c['name'] == 'eight' and c['target_path'] == TARGET and c['source_commit'] == FORK
    assert c['sha256'] == SOURCE and c['bytes'] == 440657
    assert c['git_blob'] == '249a58f695b9c69d6eed1fd3586c9039530340c5'
    assert {x['path']:x['git_blob'] for x in c['prerequisites']} == PARENTS
    proof = (raw / 'eight' / TARGET).read_bytes()
    assert len(proof) == 440657 and digest(proof) == SOURCE
    assert result['sha256'] == SOURCE and result['target_path'] == TARGET
    assert result['official'] == official and result['verdict'] == verdict
    assert result['official_attempts'] == attempts['attempts']
    assert result['import_warmups'] == attempts['warmups']
    assert attempts['attempts'][-1] == {'command':official, 'verdict':verdict}
    commands = []
    for p in sorted(raw.rglob('*.command.json')):
        command = read_json(p)
        for stream in ['stdout','stderr']:
            data = (p.parent / command[stream]).read_bytes()
            assert digest(data) == command[stream + '_sha256'], str(p)
        commands.append({'path':str(p.relative_to(raw)), 'command':command['command'], 'exit_status':command['exit_status']})
    assert official['command'][:3] == ['bash','tools/check.sh',TARGET]
    assert official['environment']['OMA_CHECK_GIT_SOURCE'] == '1'
    assert official['environment']['OMA_FC'].endswith('/formal')
    assert verdict['file'] == TARGET and verdict['target'] == TYPE
    assert verdict['prerequisite'] == 'reductions/erdos-132.R1.H1.R2.H3.R1.H2.R1.lean'
    logs = verdict.get('log','')
    matches = re.findall(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", logs)
    axioms = {a.strip() for a in matches[-1].split(',') if a.strip()} if matches else None
    nonce = re.findall(r'OMA_AUDIT_[0-9a-f]+', logs)
    stock_ok = official['exit_status'] == 0 and verdict['verdict'] == 'accepted'
    stock_ok = stock_ok and axioms is not None and axioms <= {'propext','Classical.choice','Quot.sound'}
    stock_ok = stock_ok and bool(nonce) and 'OMA guard: ok' in logs
    clean = False
    diagnostic = None
    if (raw / 'eight/standalone.command.json').exists():
        diagnostic = read_json(raw / 'eight/standalone.command.json')
        assert diagnostic['command'] == ['timeout','1800','lake','env','lean','--json','OMAStandaloneEightA0bd.lean']
        messages = [json.loads(line) for line in (raw/'eight/standalone.stdout').read_text().splitlines() if line.strip()]
        clean = diagnostic['exit_status'] == 0 and not any(x.get('severity') in {'warning','error'} for x in messages)
        clean = clean and (raw/'eight/standalone.stderr').stat().st_size == 0
        assert result['standalone'] == diagnostic
    assert result['accepted'] == bool(stock_ok) and result['clean_diagnostics'] == clean
    report = {
        'session_id':'sess-20261211-2244-a0bd', 'authenticated_at':datetime.now(timezone.utc).isoformat(),
        'run_id':RUN, 'job_id':JOB, 'workflow_head':HEAD, 'artifact_id':artifact['id'],
        'artifact_sha256':digest(archive), 'canonical_base':BASE,
        'clean_candidate_commit':source['clean_candidate_commit'], 'actual_pushed_fork_commit':FORK, 'source_sha256':SOURCE,
        'source_bytes':len(proof), 'exact_target':TYPE, 'stock_exit':official['exit_status'],
        'stock_verdict':verdict['verdict'], 'standard_axioms':sorted(axioms) if axioms is not None else None,
        'audit_nonce':nonce, 'stock_accepted':bool(stock_ok), 'standalone_clean':clean,
        'workflow_conclusion':run['conclusion'], 'job_conclusion':job['conclusion'],
        'accepted':bool(stock_ok and clean and run['conclusion']=='success' and job['conclusion']=='success'),
        'commands':commands, 'scope':'Exact stock H1 guard and identical-source standalone diagnostics; no separate expanded-type or standalone leanchecker claim.',
        'files':{str(p.relative_to(raw)):{'sha256':digest(p.read_bytes()),'bytes':p.stat().st_size} for p in sorted(raw.rglob('*')) if p.is_file()},
    }
    (root/'AUTHENTICATION.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in {'files','commands'}},indent=2))
    return 0 if report['accepted'] else 1

if __name__ == '__main__':
    sys.exit(main(Path(sys.argv[1])))
