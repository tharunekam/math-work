"""Check the three exact Erdős 552 scopes against signed singles and complete batch diffs."""
import gzip
import hashlib
import json
import re
import zipfile
from pathlib import Path

base = Path(__file__).resolve().parent
root = base.parent
single = root / 'w68-root-dispositions/certified-single-pr-union.jsonl.gz'
batch = root / 'shared-w68-receipts/w68-open-batch-paths-47503080553-1.zip'
targets = ['Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H2']
targets += [targets[0]+s for s in ('.R1.H1','.R1.H2')]
scope = '|'.join(map(re.escape,targets))
watched = re.compile(r'(?:(?:proofs|statements)/(' + scope + r')|reductions/(' + scope + r')\.R[0-9]+)\.lean\Z')
def digest(data):
    return hashlib.sha256(data).hexdigest()
def jsonrows(raw):
    return [json.loads(s) for s in gzip.decompress(raw).splitlines()]
def hits(rows):
    return [{'pr': row['pr'], 'head': row['head'], 'paths': paths} for row in rows
            if (paths := sorted(p for p in row['paths'] if watched.fullmatch(p)))]

raw = single.read_bytes()
singles = [dict(row, paths=[row['file']]) for row in jsonrows(raw)]
singlehash = digest(raw)
assert digest(batch.read_bytes()) == 'f706a93d1df72e7cff249804bcd087b4fd7f5a34802043d031424ea48169dfa0'
with zipfile.ZipFile(batch) as z:
    summary = json.loads(z.read('summary.json'))
    data = {f: z.read(f) for f in ('pr-paths.jsonl.gz','verified-versions.jsonl.gz','terminal-inventory.jsonl.gz')}
    for f,r in data.items():
        assert digest(r) == summary['checksums'][f]
    current, immutable, members = (jsonrows(raw) for raw in data.values())
pairs = lambda rows: {(r['pr'],r['head']) for r in rows}
with gzip.open(base/'actual-tail-1019-open.tsv.gz','rt') as f:
    older = {(int(n),sha) for n,sha in (line.rstrip().split('\t') for line in f)}
combined = pairs(singles) | pairs(immutable)
result = {'targets':targets,'exact_path_matcher':watched.pattern,
    'signed_single_source':{'file':single.name,'sha256':singlehash,'rows':len(singles),'hits':hits(singles)},
    'batch_source':{'artifact':15929127821, 'zip_sha256':digest(batch.read_bytes()),
       'member_sha256':{n:digest(v) for n,v in data.items()}, 'current_members':len(members),
       'current_checked':len(current),'current_unchecked':len(members)-len(current),
       'current_hits':hits(current),'all_verified_versions':len(immutable), 'all_verified_hits':hits(immutable)},
    'immutable_pr_head_union':len(combined),
    '10_19_complete_open_roster':len(older),'10_19_still_matching_immutable_pr_head':len(older & combined),
    'interpretation':'A complete current changed-file list rules out the watched filenames in that observed diff. Immutable cached revisions and 10:19 membership are historical and may differ from the current state. Other open and recently merged PRs may still contain a target.'}
out=base/'erdos552-v4-and-single-paths.json'
out.write_text(json.dumps(result,indent=2)+'\n')
print(len(singles), len(current),len(members),len(immutable),len(combined),len(older&combined),hits(immutable),hits(singles))
