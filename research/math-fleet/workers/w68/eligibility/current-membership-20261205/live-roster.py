"""Reconstruct the open PR number/head roster from a signed 48,972-PR baseline."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
import zipfile

base = Path(__file__).resolve().parent
archive = base.parent / 'native-small-sample/15917524506.zip'
with archive.open('rb') as fp:
    assert hashlib.file_digest(fp,'sha256').hexdigest()=='247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91'
cutoff = '2026-12-05T02:38:47Z'
open_prs = {}
merged_prs = {}
with zipfile.ZipFile(archive) as source:
    for line in source.open('inventories.jsonl'):
        stream, number, sha = json.loads(line)
        if stream in ('lefttosolve2/open', 'lefttosolve2/open_delta'):
            open_prs[number] = sha
        if stream in ('lefttosolve2/merged', 'lefttosolve2/merged_delta'):
            merged_prs[number] = sha
old_open = set(open_prs.items())
old_merge = set(merged_prs.items())


def records(path):
    with gzip.open(base / (path+'.jsonl.gz'), 'rt') as handle:
        return [json.loads(line) for line in handle]


spans = []
for issue_name, pr_name, since in [('since-issues-official','updated-prs-official',cutoff), *[(p+'-issues',p+'-pulls',json.loads((base/(p+'-issues.json')).read_text())['since']) for p in sys.argv[1:]]]:
    source = records(issue_name)
    issues = {row[0]:row for row in source if row[6]}
    prs = {}
    details=records(pr_name)
    exact=base/(pr_name+'-direct.jsonl')
    if exact.exists():
        details += [json.loads(line) for line in exact.read_text().splitlines()]
    for row in details:
        n = row[0]
        if n not in prs or prs[n][2] < row[2]:
            prs[n] = row
    choices = set(issues) | {n for n,row in prs.items() if row[2]>=since}
    assert not choices - set(prs)
    for n in sorted(choices):
        row = prs[n]
        issue = issues.get(n)
        if issue and issue[3] > row[2]:
            assert (issue[1],issue[5])==(row[1],row[6]), ('newer issue state requires another detail read',n)
        if row[1] == 'open':
            assert row[3] and len(row[3])==40
            open_prs[n] = row[3]
        else:
            open_prs.pop(n,None)
        if row[6]:
            assert row[7] and len(row[7])==40
            merged_prs[n] = row[7]
    spans.append({'issues':issue_name, 'pr_metadata':pr_name, 'updated_since':since, 'updated_ids':len(choices)})

assert not (set(merged_prs) & set(open_prs)), 'a PR is both merged and open'
name = 'actual-' + sys.argv[-1]
for group, table in [('open',open_prs),('merged',merged_prs)]:
    with (base/(name+'-'+group+'.tsv.gz')).open('wb') as output:
        with gzip.GzipFile(fileobj=output,mode='wb',mtime=0,filename='') as stream:
            for number,sha in sorted(table.items()):
                stream.write(f'{number}\t{sha}\n'.encode())
info = {'start_utc':'2026-12-05T02:38:48Z','overlap_sweeps':spans,'baseline_open_distinct_numbers':len(old_open),'baseline_merged_distinct_numbers':len(old_merge),'current_open':len(open_prs),'recent_merged':len(merged_prs),'current_open_identical_to_original_number_version':len(set(open_prs.items())&old_open),'current_open_additional_number_version':len(set(open_prs.items())-old_open),'recent_merged_additional_number_version':len(set(merged_prs.items())-old_merge),'unresolved_open_metadata':0,'hashes':{g:hashlib.sha256((base/(name+'-'+g+'.tsv.gz')).read_bytes()).hexdigest() for g in ('open','merged')}}
(base/(name+'-summary.json')).write_text(json.dumps(info,indent=2)+'\n');print(info)

# Include exact material updates separately so native inspection excludes stable heads.
for lane, table, original in [('open', open_prs, old_open), ('merged', merged_prs, old_merge)]:
    delta = sorted(set(table.items()) - original)
    prefix = 'exact-'+sys.argv[-1].rsplit('-',1)[-1]+'-'+lane
    (base/(prefix+'-deltas.tsv')).write_text(''.join(f'{n}\t{sha}\n' for n,sha in delta))
    (base/(prefix+'-delta-shas.txt')).write_text(''.join(sha+'\n' for sha in dict.fromkeys(sha for n,sha in delta)))
