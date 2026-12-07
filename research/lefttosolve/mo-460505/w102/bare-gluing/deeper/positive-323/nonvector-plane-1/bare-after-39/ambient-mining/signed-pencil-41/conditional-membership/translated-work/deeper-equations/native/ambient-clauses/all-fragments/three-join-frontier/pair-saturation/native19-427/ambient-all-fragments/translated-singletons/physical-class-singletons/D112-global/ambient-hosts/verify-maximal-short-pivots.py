"""Replay the maximal-pivot upper bounds and validate the frozen census hashes."""
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import sys

tab, domain, cells, roots, forced = map(Path,sys.argv[1:])
def checksum(path):return hashlib.sha256(path.read_bytes()).hexdigest()
assert checksum(domain)=='1d691ddb670f3b013c3b93e325521356618cb10dbd1d65590210df6b94514055'
assert checksum(cells)=='e0222fa8611cdb94efc0d60aab66564ad9915cb428dced6ec0b853f94986cf2b'
assert checksum(tab)=='a1886c4246ae272da214cc82acea2b781d1891530b8283fa2732e0a6053ea276'
def signed_rows(path):
    return {int(a):int(b) for a,b in (s.split() for s in path.read_text().splitlines())}
anchors={p for p,s in signed_rows(roots).items() if s==0}|{p for p,k in signed_rows(forced).items() if k==0}
table=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(tab.open(),delimiter='\t')]
assert len({r['axis'] for r in table})==len(table)==1093
assert anchors=={1,755,778,909,967}
for r in table:
    assert r['required_short_neighbors']==len(anchors)
    assert 0<=r['available_required']<=len(anchors)
    assert (r['covered_axes']==1093)==(r['first_missing_axis']==-1)
active=[r for r in table if r['closed_neighbors']>=112]
with_all=[r for r in active if r['available_required']==len(anchors)]
complete=[r for r in with_all if r['covered_axes']==1093]
assert len(active)==733 and len(with_all)==len(complete)==361
print(json.dumps({'condition':'original specimen 323 with D112=1637; pivot short of weight 12',
    'table_sha256':checksum(tab),'axes':1093,'eligible_short_axes_before_pivot_tests':len(active),
    'anchors':sorted(anchors),'remaining_upper_bound':len(complete),
    'ruled_out_as_maximal_among_eligible_shorts':len(active)-len(complete),
    'additional_full_coverage_failures_after_anchor_test':len(with_all)-len(complete),
    'remaining_physical_axis_ids':[r['axis'] for r in complete]},separators=(',',':')))
