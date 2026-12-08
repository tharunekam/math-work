"""Preview the first unprocessed eligible catalogue item while the active worker continues."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

import walk
from filing_status import CanonicalFilings

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--target", help="Check an exact target without changing the next-item preview")
parser.add_argument("--upstream", type=Path, help="Use an existing current canonical Git checkout")
parser.add_argument("--ref", default="HEAD", help="Immutable commit or ref in the supplied checkout")
args = parser.parse_args()
if args.upstream is not None:
    args.upstream = args.upstream.resolve()
os.chdir(root)
with walk.locked(False):
    epoch, ledger, active = walk.journal_state()
    order = enumerate(walk.read_index(), 1)
    if args.target:
        rank, key, status = next(((i, k, s) for i, (k, s) in order if k == args.target),
                                 (None, args.target, "outside-snapshot"))
    else:
        if len(active) != 1:
            raise ValueError("Expected one active catalogue worker")
        rank, key, status = next((i, k, s) for i, (k, s) in order
                                 if s in walk.ELIGIBLE and ledger.get(k, {}).get("decision") in (None, "reopen"))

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
with tempfile.TemporaryDirectory() as scratch:
    checkout = args.upstream
    if checkout is None:
        checkout = Path(scratch) / "upstream"
        subprocess.run(["git", "clone", "--quiet", "--depth=1", "--filter=blob:none", "--no-checkout",
                        "https://github.com/lefttosolve2/open-math-agents.git", str(checkout)], check=True)
    canonical = CanonicalFilings(checkout, args.ref).disposition(key, data, folder)
seen = {}
for view in (foreign_view, other_view):
    for name, filing in view['earliest'].items():
        if name.casefold() in {path.casefold(), key.casefold()}:
            seen[filing['pr']] = filing
out = dict(surveyed_utc=datetime.now(timezone.utc).isoformat(), catalogue_epoch=epoch,
           active=active[0] if active else None, active_worker=ledger[active[0]]['owner'] if active else None, following_snapshot_ordinal=rank,
           preview=key, target_path=path, snapshot_status=status, site_kind=data.get('kind'),
           title=data.get('title'), live_workers=data.get('liveAgents'), site_claim=data.get('claim'),
           site_solution=data.get('solution'), canonical_filing=canonical, reduction_steps=len(data.get('steps') or []),
           all_handle_signed_filing=signed['earliest'].get(path), site_indexed_prs=list(seen.values()),
           sources=urls, scope='Read-only preview. Verify GitHub open PR files, signed filing order, live site status and central ownership before claiming.')
if args.target:
    print(json.dumps(out, ensure_ascii=False, indent=2))
    if not canonical["continue_prefiling"]:
        raise SystemExit(3)
else:
    (root/'next-preview.json').write_text(json.dumps(out, ensure_ascii=False, indent=2) + '\n')
    print(key, rank, status, canonical["status"], out['live_workers'], len(seen))
