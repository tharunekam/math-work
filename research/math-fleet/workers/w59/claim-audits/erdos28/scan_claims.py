"""Read each fleet worker's own Git tip and the exact Erdős 28 filing paths."""

import datetime
import hashlib
import json
import os
import re
import subprocess
import time
import urllib.parse
import urllib.request
from collections import defaultdict
from pathlib import Path

REPO = 'https://github.com/tharunekam/math-work.git'
FORK = 'https://github.com/tharunekam/open-math-agents.git'
UPSTREAM = 'https://github.com/lefttosolve2/open-math-agents.git'
PARENT = 'Erdos28.erdos_28.R1.H1.R3.H1'
CHILDREN = [PARENT + '.R1.H' + str(i) for i in range(1, 5)]
TARGETS = [PARENT, *CHILDREN]
PATHS = ['proofs/' + x + '.lean' for x in TARGETS]
FAMILY = re.compile(r'erd[oö]s(?:[\s/_-]*(?:problems?|probl[eè]me))?[\s._/-]*28(?!\d)', re.I)
RECORD = re.compile(r'(?:^|[-_./])(?:claims?|state|status|leases?|target|tasks?|assignments?|ownership|checkpoint|handoff|ready|register|registry|tracking|intake|worker|progress|run|control)(?:$|[-_./])', re.I)
TEXT = {'.json', '.jsonl', '.md', '.txt', '.yaml', '.yml', '.csv', '.tsv', '.toml'}
STAMP = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
OUT = Path('claim-scan.json')
receipt = {'started_at': STAMP(), 'run_id': os.environ['GITHUB_RUN_ID'],
           'source_commit': os.environ['GITHUB_SHA'], 'targets': TARGETS, 'stages': {}}
work = Path('objects.git')


def save():
    OUT.write_text(json.dumps(receipt, ensure_ascii=False, separators=(',', ':')) + '\n')


def git(*args, data=None):
    return subprocess.run(['git', '-C', str(work), *args], input=data,
                          stdout=subprocess.PIPE, check=True).stdout


def refs(prefix):
    lines = git('for-each-ref', '--format=%(refname) %(objectname)', prefix).decode().splitlines()
    return {line.split()[0].removeprefix(prefix): line.split()[1] for line in lines}


def catalog(sha, recursive=True):
    flags = ['-r'] if recursive else []
    for row in git('ls-tree', '-z', *flags, sha).split(b'\0'):
        if row:
            meta, rawpath = row.split(b'\t', 1)
            _, typ, oid = meta.decode().split()
            yield rawpath.decode('utf-8', 'surrogateescape'), typ, oid


def remote_refs(remote, patterns):
    result = {}
    for line in git('ls-remote', '--heads', remote, *patterns).decode().splitlines():
        sha, ref = line.split()
        result[ref.removeprefix('refs/heads/')] = sha
    return result


def file_ids(branch, path):
    output = git('ls-tree', branch, '--', path).decode().splitlines()
    return [line.split()[2] for line in output]


def preview(text, match):
    line = text[:match.start()].count('\n') + 1
    excerpt = ' '.join(text[max(0, match.start()-58):match.end()+115].split())
    return {'line': line, 'excerpt': excerpt}


def read_site():
    result = {}
    for route in ('queue', 'pending'):
        q = {'view': 'earliest', 'paths': ','.join(PATHS)}
        if route == 'pending':
            q['by'] = 'tharunekam'
        url = 'https://lefttosolve.com/api/' + route + '?' + urllib.parse.urlencode(q)
        req = urllib.request.Request(url, headers={'User-Agent': 'tharunekam-math-work-public-claim-audit/1', 'Cache-Control': 'no-cache'})
        for attempt in range(3):
            try:
                with urllib.request.urlopen(req, timeout=40) as r:
                    payload = r.read()
                obj = json.loads(payload)
                if not isinstance(obj.get('earliest'), dict) or (route == 'queue' and obj.get('live') is not True):
                    raise ValueError('unexpected response shape')
                result[route] = {'observed_at': STAMP(), 'url': url,
                                 'sha256': hashlib.sha256(payload).hexdigest(), 'response': obj}
                break
            except Exception:
                if attempt == 2:
                    raise
                time.sleep(3 + 3 * attempt)
    return result


def worker_scan():
    fleet = refs('refs/audit/fleet/')
    if not fleet:
        raise ValueError('no fleet references fetched')
    tips = {}
    blobs = defaultdict(list)
    file_hits = []
    for branch, head in sorted(fleet.items()):
        m = re.match(r'w(\d+)(?:$|[^0-9])', branch, re.I)
        # Named supporting refs still contribute global claim and status records.
        own = ('/w' + m.group(1) + '/') if m else None
        records = []
        for path, typ, obj in catalog(head):
            if typ != 'blob':
                continue
            low = path.lower()
            if FAMILY.search(path):
                file_hits.append([branch, path, obj])
            if Path(low).suffix not in TEXT:
                continue
            fn = low.rsplit('/', 1)[-1]
            under = bool(own and own in '/' + low)
            own_rel = low.split(own, 1)[-1] if under else ''
            claim = bool(re.search(r'(?:^|[/._-])claims?(?:$|[/._-])', low))
            top_tracking = fn in ('state.json', 'status.json', 'control.json', 'progress.json') and (
                '/workers/' not in low or under)
            record = (claim or top_tracking or
                      (under and (bool(RECORD.search(fn)) or own_rel.count('/') == 0)))
            if record:
                records.append([path, obj])
                blobs[obj].append((branch, path))
        tips[branch] = {'head': head, 'worker': m.group(1) if m else None,
                        'files_inspected': records}
    for branch, filename in [('operations', 'research/agent-operations/CONTROL.json'),
                             ('legacy', 'research/math-fleet/CONTROL.json'),
                             ('baseline', 'verification/oma-publication/ready.json')]:
        ref = 'refs/audit/' + branch
        obj, = file_ids(ref, filename)
        blobs[obj].append((branch, filename))
        receipt[branch] = {'head': git('rev-parse', ref).decode().strip(), 'path': filename, 'blob': obj}
    print(f'Inspecting {len(blobs)} distinct claim and tracking blobs across {len(fleet)} fleet tips', flush=True)
    ids = sorted(blobs)
    for start in range(0, len(ids), 128):
        batch = ids[start:start+128]
        git('fetch', '--quiet', '--no-tags', '--no-write-fetch-head', '--recurse-submodules=no',
            '--filter=blob:none', '--stdin', 'origin', data=('\n'.join(batch)+'\n').encode())
    hits = []
    for obj in ids:
        raw = git('cat-file', 'blob', obj)
        text = raw.decode('utf-8', 'replace')
        matches = list(FAMILY.finditer(text))
        if matches:
            hits.append({'blob': obj, 'sources': blobs[obj], 'matches': len(matches),
                         'exact': [x for x in TARGETS if x in text],
                         'sample': [preview(text, m) for m in matches[:3]]})
    receipt['fleet'] = {'refs': tips, 'distinct_blobs_read': len(ids), 'path_hits': file_hits,
                        'content_hits': hits, 'refs_without_own_worker_records': [
                            k for k, v in tips.items() if v['worker'] and not any(
                                '/w'+v['worker']+'/' in '/'+p.lower() for p, _ in v['files_inspected'])]}
    print('Fleet matches:', json.dumps([{'blob': h['blob'], 'sample': h['sample'][:1],
          'sources': h['sources'][:2]} for h in hits[:30]], ensure_ascii=False))
    print('Family-bearing paths:', len(file_hits), 'records:', len(hits))
    return {'research/math-fleet/'+k: v for k, v in fleet.items()}


def proof_trees():
    fork = refs('refs/audit/fork/')
    up = git('rev-parse', 'refs/audit/upstream').decode().strip()
    if not fork:
        raise ValueError('empty fork branch inventory')
    dirs = {}
    cache = {}
    def index(tip):
        if tip in dirs:
            return dirs[tip]
        roots = git('ls-tree', tip, '--', 'proofs', 'reductions').decode().splitlines()
        found = {}
        for line in roots:
            meta, name = line.split('\t', 1)
            oid = meta.split()[2]
            if oid not in cache:
                cache[oid] = {p: b for p, typ, b in catalog(oid, False)
                              if typ == 'blob' and p.startswith(PARENT)}
            found.update({name+'/'+k: v for k,v in cache[oid].items()})
        dirs[tip] = found
        return found
    canonical = index(up)
    changed = {}
    for branch, tip in fork.items():
        found = index(tip)
        delta = {k: v for k,v in found.items() if canonical.get(k) != v}
        if delta:
            changed[branch] = delta
    receipt['publication_refs'] = {'upstream': up, 'canonical_parent_and_children': canonical,
                                   'fork_heads': fork, 'fork_different_or_added_paths': changed}
    print('Canonical paths:', json.dumps(canonical), 'fork branches with differing paths:', len(changed))
    return fork, up


save()
subprocess.run(['git', 'clone', '--quiet', '--bare', '--filter=blob:none', '--depth=1',
                '--single-branch', '--branch', 'math-fleet-control', '--no-tags', REPO, str(work)], check=True)
git('fetch', '--quiet', '--filter=blob:none', '--depth=1', '--no-tags', 'origin',
    '+refs/heads/research/math-fleet/*:refs/audit/fleet/*',
    '+refs/heads/agent-operations:refs/audit/operations',
    '+refs/heads/math-fleet-control:refs/audit/legacy',
    '+refs/heads/main:refs/audit/baseline')
fleet_snapshot = worker_scan()
receipt['stages']['fleet_finished_at'] = STAMP()
save()
git('remote', 'add', 'fork', FORK)
git('remote', 'add', 'upstream', UPSTREAM)
git('fetch', '--quiet', '--filter=blob:none', '--depth=1', '--no-tags', 'upstream',
    '+refs/heads/main:refs/audit/upstream')
git('fetch', '--quiet', '--filter=blob:none', '--depth=1', '--no-tags', 'fork',
    '+refs/heads/*:refs/audit/fork/*')
fork_snapshot, upstream_snapshot = proof_trees()
receipt['stages']['git_finished_at'] = STAMP()
save()
receipt['priority'] = read_site()
receipt['stages']['priority_finished_at'] = STAMP()
save()
fleet_snapshot.update({'agent-operations':receipt['operations']['head'], 'math-fleet-control':receipt['legacy']['head'],
                       'main':receipt['baseline']['head']})
live_sets = [(fleet_snapshot, remote_refs('origin', ['research/math-fleet/*','agent-operations','math-fleet-control','main'])),
             (fork_snapshot, remote_refs('fork', ['*'])),
             ({'main':upstream_snapshot}, remote_refs('upstream', ['main']))]
receipt['moving_refs_at_finish'] = {
    label: {k:[a.get(k), b.get(k)] for k in sorted(a.keys() | b.keys()) if a.get(k) != b.get(k)}
    for label,(a,b) in zip(('fleet','fork','upstream'),live_sets)}
receipt['finished_at'] = STAMP()
save()
print('Site priority:', json.dumps({k:v['response']['earliest'] for k,v in receipt['priority'].items()}))
print('Changed refs:', json.dumps(receipt['moving_refs_at_finish']))
print('Receipt SHA-256:', hashlib.sha256(OUT.read_bytes()).hexdigest())
