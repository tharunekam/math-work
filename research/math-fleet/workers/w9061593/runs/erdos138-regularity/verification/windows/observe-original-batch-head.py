"""Observe the public batch's authoritative REST and Git inputs on one hosted runner."""
import base64
import datetime
import json
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.request import Request, urlopen

upstream = 'lefttosolve2/open-math-agents'
fork = 'tharunekam/open-math-agents'
number = 222000
fork_ref = 'refs/heads/batch-erdos138-regularity-increment-w9061593'
token = os.environ['GH_TOKEN']
expected = '7def0ab427ac865bd3b0d20ca2334b6d915de985'
start = datetime.datetime.now(datetime.timezone.utc).isoformat()
target = Path.cwd() / 'results' / 'upstream-222000-observation.json'
target.parent.mkdir(parents=True, exist_ok=True)
report = {'started_utc': start, 'repository': upstream, 'number': number, 'expected_head': expected,
          'workflow_run': os.environ.get('GITHUB_RUN_ID'), 'errors': []}
headers = {'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
           'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'E138-original-batch-observation'}
git_env = os.environ.copy()
git_env.update({'GIT_TERMINAL_PROMPT': '0', 'GIT_CONFIG_COUNT': '1',
                'GIT_CONFIG_KEY_0': 'http.https://github.com/.extraheader',
                'GIT_CONFIG_VALUE_0': 'AUTHORIZATION: basic ' +
                    base64.b64encode(('x-access-token:' + token).encode()).decode()})
def rest(path):
    with urlopen(Request('https://api.github.com/repos/' + upstream + '/' + path, headers=headers),
                 timeout=35) as resp:
        return json.load(resp)
def git(repo, *args, timeout=300):
    run = subprocess.run(['git', '-C', str(repo), *args], env=git_env, capture_output=True,
                         text=True, encoding='utf-8', errors='replace', timeout=timeout)
    if run.returncode:
        raise RuntimeError('git ' + args[0] + ' returned ' + str(run.returncode) + ': ' + run.stderr[-450:])
    return run.stdout.strip()
def save():
    report['saved_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    target.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
try:
    data = rest('pulls/' + str(number))
    report['pull'] = {'head': data['head']['sha'], 'state': data['state'], 'merged': data['merged'],
        'changed_files': data['changed_files'], 'merge_commit_sha': data['merge_commit_sha'],
        'head_repository': data['head']['repo']['full_name'], 'head_ref': data['head']['ref']}
    files = rest('pulls/' + str(number) + '/files?per_page=100')
    report['pull_files'] = [{'path': f['filename'], 'status': f['status'], 'blob': f['sha']} for f in files]
except Exception as exc:
    report['errors'].append('REST read: ' + str(exc))
save()
with tempfile.TemporaryDirectory() as temp:
    p = Path(temp)
    try:
        git(p, 'init', '--quiet')
        git(p, 'remote', 'add', 'origin', 'https://github.com/' + upstream + '.git')
        git(p, 'config', 'remote.origin.promisor', 'true')
        git(p, 'config', 'remote.origin.partialclonefilter', 'tree:0')
        report['fork_git_ref'] = git(p, 'ls-remote', 'https://github.com/' + fork + '.git', fork_ref)
        report['upstream_advertised_git_refs'] = git(p, 'ls-remote', 'origin', 'refs/heads/main',
            'refs/pull/222000/head', 'refs/pull/222000/merge').splitlines()
        save()
        git(p, 'fetch', '-q', '--no-tags', '--no-recurse-submodules', '--filter=tree:0', 'origin',
            '+refs/heads/main:refs/batch/main', '+refs/pull/222000/head:refs/batch/head', timeout=600)
        head = git(p, 'rev-parse', 'refs/batch/head')
        main = git(p, 'rev-parse', 'refs/batch/main')
        mb = git(p, 'merge-base', main, head)
        report['batch_git'] = {'main': main, 'head': head, 'merge_base': mb,
            'matches_rest': head == report.get('pull', {}).get('head'), 'matches_repair': head == expected}
        save()
        paths = []
        diff = git(p, 'diff', '--name-status', '--no-renames', '-z', mb, head).rstrip('\x00')
        parts = diff.split('\x00') if diff else []
        for status, path in zip(parts[::2], parts[1::2], strict=True):
            paths.append({'status': status, 'path': path,
                          'blob': None if status == 'D' else git(p, 'rev-parse', head + ':' + path)})
        report['batch_git']['files'] = paths
    except Exception as exc:
        report['errors'].append('Git read: ' + str(exc))
save()
print(target.read_text(encoding='utf-8'), flush=True)
