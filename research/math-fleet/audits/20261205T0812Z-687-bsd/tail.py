"""Authenticate changed PR paths after the native roster's start time."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import time
import urllib.request
from zipfile import ZipFile

UTC = dt.timezone.utc
START = dt.datetime(2026, 12, 5, 2, 38, 48, tzinfo=UTC)
REPO = 'lefttosolve2/open-math-agents'
TARGETS = ('Erdos687.erdos_687.parts.i', 'wp-birch-and-swinnerton-dyer-conjecture')
TOKEN = os.environ['GITHUB_TOKEN']
EVIDENCE = Path('tail-evidence')
EVIDENCE.mkdir(exist_ok=True)
GAPS = []


def stamp(d):
    return d.isoformat(timespec='seconds').replace('+00:00', 'Z')


def api(document):
    data = json.dumps({'query': document}).encode()
    for attempt in range(5):
        req = urllib.request.Request('https://api.github.com/graphql',data=data)
        req.add_unredirected_header('Authorization', 'Bearer ' + TOKEN)
        req.add_header('User-Agent', 'math-work-path-audit')
        try:
            with urllib.request.urlopen(req, timeout=100) as response:
                result = json.load(response)
            if result.get('errors'):
                raise RuntimeError(json.dumps(result['errors'])[:1000])
            return result['data']
        except Exception:
            if attempt == 4:
                raise
            time.sleep(2 ** attempt)


def page(cursor):
    return '' if not cursor else ',after:'+json.dumps(cursor)


def roster(first, last, kind):
    label = 'is:open updated:' if kind == 'open' else 'is:merged merged:'
    query = 'repo:'+REPO+' is:pr '+label+stamp(first)+'..'+stamp(last)
    cursor = None
    found = []
    while True:
        clause = 'search(type:ISSUE,first:100,query:'+json.dumps(query)+page(cursor)+')'
        batch = api('{'+clause+'{issueCount pageInfo{hasNextPage endCursor} nodes{...on PullRequest{number headRefOid baseRefOid merged mergedAt}}}}')['search']
        if batch['issueCount'] >= 1000:
            middle = first+(last-first)//2
            midpoint = middle.replace(microsecond=0)
            if midpoint <= first:
                raise RuntimeError('Unrepresentable overflowing one-second window')
            return roster(first,midpoint,kind) + roster(midpoint+dt.timedelta(seconds=1),last,kind)
        found.extend(batch['nodes'])
        if not batch['pageInfo']['hasNextPage']:
            break
        cursor = batch['pageInfo']['endCursor']
    if batch['issueCount'] != len({v['number'] for v in found}):
        GAPS.append([kind,query,'roster_count_disagreement',batch['issueCount'],len(found)])
    return [dict(row,stream=kind,window=query) for row in found]


def repository(internal):
    return api('{repository(owner:"lefttosolve2",name:"open-math-agents"){'+internal+'}}')['repository']


def pick(path):
    return any(path.startswith(k+'/'+t+'.') and path.endswith('.lean')
               for k in ('proofs','reductions','statements') for t in TARGETS)


def read_changed(chunk):
    # GraphQL charges one unit per file connection, and top-level path strings
    # avoid the large patch bodies returned by the REST files endpoint.
    pending = {str(v['number']):None for v in chunk}
    records = {str(v['number']):dict(number=v['number'],expected_head=v['headRefOid'],
        identity=None,files=[],hits=[],complete=False) for v in chunk}
    while pending:
        atoms = []
        for n,cursor in pending.items():
            atom = 'p'+n+':pullRequest(number:'+n+'){headRefOid baseRefOid changedFiles files(first:100'+page(cursor)+'){totalCount pageInfo{hasNextPage endCursor} nodes{path changeType}}}'
            atoms.append(atom)
        data = repository(' '.join(atoms))
        next_page = {}
        for n in pending:
            rec = records[n]
            val = data['p'+n]
            if val is None:
                GAPS.append([n,'missing_pr']);continue
            valfiles = val['files']
            ident = [val['headRefOid'],val['baseRefOid'],val['changedFiles']]
            if rec['identity'] and ident != rec['identity']:
                GAPS.append([n,'changed_while_reading',rec['identity'],ident]);continue
            if ident[0] != rec['expected_head']:
                GAPS.append([n,'head_changed_from_roster',rec['expected_head'],ident[0]])
            rec['identity'] = ident
            for f in valfiles['nodes']:
                rec['files'].append([f['changeType'],f['path']])
                if pick(f['path']):
                    rec['hits'].append([f['changeType'],f['path']])
            if valfiles['pageInfo']['hasNextPage']:
                next_page[n] = valfiles['pageInfo']['endCursor']
            elif len(set(x[1] for x in rec['files'])) != ident[2] or valfiles['totalCount'] != ident[2]:
                GAPS.append([n,'file_count_disagreement',ident[2],valfiles['totalCount'],len(rec['files'])])
            else:
                rec['complete'] = True
        pending = next_page
    return records.values()


def main():
    end = dt.datetime.now(UTC).replace(microsecond=0)
    # Fresh GITHUB_TOKEN is limited to the owning repository for writes.
    # Its cross-repository access is used only to read public upstream data.
    baseline = Path('baseline.zip')
    url = 'https://api.github.com/repos/tharunekam/math-work/actions/artifacts/15917524506/zip'
    req = urllib.request.Request(url)
    req.add_unredirected_header('Authorization', 'Bearer '+TOKEN)
    with urllib.request.urlopen(req, timeout=60) as f:
        contents = f.read()
    if hashlib.sha256(contents).hexdigest() != '247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91':
        raise ValueError('Historical roster archive digest mismatch')
    baseline.write_bytes(contents)
    historical = set()
    with ZipFile(baseline) as z, z.open('git-observations.jsonl') as f:
        for line in f:
            source,label,sha,*_ = json.loads(line)
            if source.startswith('lefttosolve2/') and isinstance(label,int):
                historical.add((label,sha))
    first = START
    union = {}
    with (EVIDENCE/'roster.jsonl').open('w') as out:
        while first <= end:
            last = min(first + dt.timedelta(minutes=19,seconds=59),end)
            for kind in ('open','merged'):
                rows = roster(first,last,kind)
                for row in rows:
                    out.write(json.dumps(row,separators=(',',':'))+'\n')
                    union[row['number']] = row
                out.flush()
                print('roster',kind,stamp(first),len(rows),flush=True)
            first = last + dt.timedelta(seconds=1)
    delta = [v for v in union.values() if (v['number'],v['headRefOid']) not in historical]
    hits = {}
    checked = 0
    print('inventory',len(union),'new heads',len(delta),flush=True)
    with (EVIDENCE/'changes.jsonl').open('w') as out:
        for start in range(0,len(delta),12):
            for row in read_changed(delta[start:start+12]):
                out.write(json.dumps(row,separators=(',',':'))+'\n')
                if row['hits']:
                    hits[row['number']] = row['hits']
                    print('TARGET FILING',row['number'],row['hits'],flush=True)
                checked += int(row['complete'])
            out.flush()
            if start % 120 == 0:
                print('new heads checked',checked,'/',len(delta),flush=True)
    summary = dict(start=stamp(START),end=stamp(end),observations=len(union),new_heads=len(delta),
                   checked_new_heads=checked,covered_by_immutable_history=len(union)-len(delta),
                   hits=hits,gaps=GAPS,evidence_sha256={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in EVIDENCE.glob('*.jsonl')})
    (EVIDENCE/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,separators=(',',':')),flush=True)
    return int(bool(GAPS) or checked != len(delta))


if __name__ == '__main__':
    raise SystemExit(main())
