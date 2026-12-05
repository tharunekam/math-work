"""Read upstream main, both public priority queues, and the owner's open GitHub PR files."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
from urllib.parse import urlencode


REPO = 'lefttosolve2/open-math-agents'
OWNER = 'tharunekam'


def get(url, query):
    full = url + '?' + urlencode(query)
    result = subprocess.check_output(['curl', '-fsSL', '--retry', '2', '--max-time', '25', full])
    return json.loads(result)


def owner_prs():
    def github(path, **query):
        return get('https://api.github.com/' + path, query)
    rows = github('search/issues', q=f'repo:{REPO} is:pr is:open author:{OWNER} base:main', per_page=100)
    if rows.get('incomplete_results') or len(rows['items']) != rows['total_count']:
        raise ValueError('incomplete GitHub open-PR search for the filing account')
    found = {}
    for item in rows['items']:
        number, page = item['number'], 1
        while True:
            files = github(f'repos/{REPO}/pulls/{number}/files', per_page=100, page=page)
            for file in files:
                found.setdefault(file['filename'], []).append(number)
                if 'previous_filename' in file:
                    found.setdefault(file['previous_filename'], []).append(number)
            if len(files) < 100:
                break
            if page >= 30:
                raise ValueError('GitHub PR changed-file response may be truncated')
            page += 1
    return found


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--held', type=Path, required=True)
    p.add_argument('--upstream', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    held = json.loads(args.held.read_bytes())
    parent = held['prerequisite']
    children = [row['path'] for row in held['children']]
    solved_root = 'proofs/oeis-a401119.lean'
    solved_h4 = 'proofs/oeis-a401119.R1.H4.lean'
    targets = children + [solved_root, solved_h4]
    def git(*cmd):
        return subprocess.check_output(['git', '-C', args.upstream, *cmd])
    if git('remote','get-url','origin').decode().strip().removesuffix('.git') != 'https://github.com/' + REPO:
        raise ValueError('expected upstream repository')
    git('fetch','--quiet','--depth','1','--no-tags','--filter=tree:0','origin','refs/heads/main')
    head = git('rev-parse', 'FETCH_HEAD').decode().strip()
    files = {}
    for line in git('ls-tree', head, '--', parent['path'], *targets).decode().splitlines():
        details,path=line.split('\t',1); files[path]=details.split()[2]
    parent_ok = files.get(parent['path']) == parent['git_blob']
    if parent_ok:
        sha=hashlib.sha256(git('show',head+':'+parent['path'])).hexdigest()
        if sha != parent['sha256']:
            raise ValueError('canonical parent content differs from expected SHA256')
    now = datetime.datetime.now(datetime.timezone.utc)
    query = {'view':'earliest','paths':','.join(targets),'t':str(int(now.timestamp()))}
    with ThreadPoolExecutor(3) as pool:
        pending_future=pool.submit(get,'https://lefttosolve.com/api/pending',dict(query,by=OWNER))
        queue_future=pool.submit(get,'https://lefttosolve.com/api/queue',query)
        own_future=pool.submit(owner_prs) if parent_ok else None
        pending=pending_future.result();queue=queue_future.result();own=own_future.result() if own_future else {}
    if not isinstance(pending.get('earliest'),dict) or queue.get('live') is not True or not isinstance(queue.get('earliest'),dict):
        raise ValueError('both priority-queue responses are required')
    def conflicts(path):
        reasons=[]
        if path in files:reasons.append({'canonical_blob':files[path]})
        if path in queue['earliest']:reasons.append({'signed_queue':queue['earliest'][path]})
        for key,value in pending['earliest'].items():
            if key.lower() in {path.lower(),Path(path).stem.lower()}:
                reasons.append({'earlier_pr':value})
        if path in own:reasons.append({'own_prs':own[path]})
        return reasons
    checked=[]
    for row in held['children']:
        path=row['path'];issues=conflicts(path)
        if files.get(solved_root):issues.append({'root_solved':files[solved_root]})
        if row['slot']=='H4.R1' and conflicts(solved_h4):issues.append({'direct_H4_proof':conflicts(solved_h4)})
        checked.append({'slot':row['slot'],'path':path,'issues':issues,'eligible':parent_ok and not issues})
    record={'checked_at':now.isoformat(),'upstream_commit':head,'parent_path':parent['path'],'parent_blob':files.get(parent['path']),
            'parent_verified':parent_ok,'pending':pending,'signed_queue':queue,'owner_prs_surveyed':bool(own_future),'slots':checked}
    args.output.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({'upstream_commit':head,'parent_verified':parent_ok,'slots':checked}))


if __name__ == '__main__':
    main()
