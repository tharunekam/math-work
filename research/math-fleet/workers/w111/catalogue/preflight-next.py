"""Preview the first unprocessed eligible catalogue item while the active worker continues."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

import walk

root = Path(__file__).resolve().parent
os.chdir(root)
with walk.locked(False):
    epoch, ledger, active = walk.journal_state()
    if len(active) != 1:
        raise ValueError('Expected one active catalogue worker')
    rank, key, status = next(
        (i, k, s) for i, (k, s) in enumerate(walk.read_index(), 1)
        if s in walk.ELIGIBLE and ledger.get(k, {}).get('decision') in (None, 'reopen')
    )

api = 'https://www.lefttosolve.com/api/'
folder = 'statements' if status == 'needs-statement' else 'proofs'
path = f'{folder}/{key}.lean'
query = {'view': 'earliest', 'paths': path}
# Each pending view excludes its `by` account. The signed queue includes all accounts.
urls = [api + 'problems/' + quote(key, safe=''), api + 'queue?' + urlencode(query)]
urls.extend(api + 'pending?' + urlencode(dict(query, by=account)) for account in ('tharunekam', 'lefttosolve2'))


def read(url):
    request = Request(url, headers={'Accept': 'application/json', 'User-Agent': 'Mozilla/5.0'})
    with urlopen(request, timeout=30) as response:
        return json.load(response)


with ThreadPoolExecutor(max_workers=4) as pool:
    data, signed, foreign_view, other_view = pool.map(read, urls)
if data.get('id') != key or not all(isinstance(v.get('earliest'), dict) for v in (signed, foreign_view, other_view)):
    raise ValueError('Incomplete catalogue or filing-priority response')
seen = {}
for view in (foreign_view, other_view):
    for name, filing in view['earliest'].items():
        if name.casefold() in {path.casefold(), key.casefold()}:
            seen[filing['pr']] = filing
out = dict(surveyed_utc=datetime.now(timezone.utc).isoformat(), catalogue_epoch=epoch,
           active=active[0], active_worker=ledger[active[0]]['owner'], following_snapshot_ordinal=rank,
           preview=key, target_path=path, snapshot_status=status, site_kind=data.get('kind'),
           title=data.get('title'), live_workers=data.get('liveAgents'), site_claim=data.get('claim'),
           site_solution=data.get('solution'), reduction_steps=len(data.get('steps') or []),
           all_handle_signed_filing=signed['earliest'].get(path), site_indexed_prs=list(seen.values()),
           sources=urls, scope='Read-only preview. Verify GitHub open PR files, signed filing order, live site status and central ownership before claiming.')
(root/'next-preview.json').write_text(json.dumps(out, ensure_ascii=False, indent=2) + '\n')
print(key, rank, status, out['live_workers'], len(seen))
