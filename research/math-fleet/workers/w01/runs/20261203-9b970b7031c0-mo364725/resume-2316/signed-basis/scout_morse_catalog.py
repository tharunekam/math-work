"""Read-only catalog screen. Run in the session's scratch root."""
import gzip
import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

data = Path('/workspace/scratch/f1d5558bde9c/submission/data')
scope = Path('fleet/cas-20261204005414-control.json')
assignments = json.loads(scope.read_text())['assignments']
records = defaultdict(lambda: {'title': '', 'texts': [], 'sources': []})
def add(pid, title, text, source):
    row = records[pid]
    row['title'] = title or row['title']
    row['texts'].append(text)
    row['sources'].append(source)

for source in ['catalog.json', 'extra.json']:
    for row in json.loads((data/source).read_text())['problems']:
        add(row['id'], row['title'], row.get('statement','')+' '+row.get('lean',''), source)
for row in json.loads((data/'extra2.json').read_text())['rows']:
    add(row[0], row[1], row[4], 'extra2.json')
for row in json.load(gzip.open(data/'extra3.json.gz','rt'))['rows']:
    add('mo-'+str(row[0]), row[1], row[9], 'extra3.json.gz')
for pid, row in json.loads((data/'statements.json').read_text()).items():
    add(pid, '', row.get('lean',''), 'statements.json')

def owner(pid):
    shard = int.from_bytes(hashlib.sha256(pid.encode()).digest(),'big') % 10 + 1
    return assignments.get(pid, f'w{shard:02}')

def terms(text):
    text = text.lower().replace('-', ' ')
    match = lambda regex: bool(re.search(regex, text))
    hits = []
    if match(r'discrete morse|morse match|acyclic match|gradient pair|uniquely restricted match|matching.{0,20}hasse|hasse.{0,20}matching'):
        hits.append('morse_matching')
    if match(r'term rank|structural rank|generic rank|zero.nonzero pattern|zero pattern|support pattern') and match(r'match|incidence|simplic|boundar|triangular'):
        hits.append('support_rank')
    if match(r'simplic|faces? of a simplex|face poset|hasse diagram') and match(r'rank|match|acyclic|triangular minor|critical cell') and match(r'boundar.{0,10}matri|incidence matri|morse|acyclic match|match.{0,30}facet|match.{0,30}face|simplicial matroid|triangular minor'):
        hits.append('simplicial_incidence')
    if match(r'spanning.{0,9}tree|hypertree') and match(r'simplicial complex|simplicial homology|betti number|integral homology'):
        hits.append('spanning_tree')
    return hits

candidates = []
for pid,row in records.items():
    title = row['title']
    hit = terms(title + ' '+' '.join(row['texts']))
    if hit:
        candidates.append({'id':pid, 'title':title, 'owner':owner(pid), 'hits':hit, 'sources':row['sources']})
out={'catalog_ids':len(records), 'w01_ids':sum(owner(i)=='w01' for i in records), 'candidate_rows':candidates}
if len(sys.argv)>1:
    for pid in sys.argv[1:]:
        print(pid, records[pid]['title'], '\n', ' '.join(records[pid]['texts'])[:9000])
else:
    print(json.dumps(out,indent=2))
