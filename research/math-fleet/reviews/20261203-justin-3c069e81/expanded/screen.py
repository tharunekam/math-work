from collections import defaultdict
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess

here = Path(__file__).resolve().parent
catalog_sha = 'f6ef7124a8569d2549c2614c6cf64e8da9b32d5e'
parser = argparse.ArgumentParser(description='Replay the solved/no-Lean PR tip screen.')
parser.add_argument('awards_clone', type=Path, help='Path to a Git clone containing the catalog snapshot.')
parser.add_argument('--out', type=Path, default=here / 'screen-results.json')
args = parser.parse_args()
catalog = subprocess.check_output(
    ['git', '-C', str(args.awards_clone), 'show', f'{catalog_sha}:problems/README.md'],
    text=True,
)
heads = (here / 'pr-heads.tsv').read_text().splitlines()
issues = defaultdict(list)
for row in heads:
    sha, number, subject = row.split(' ', 2)
    for identifier in set(re.findall(r'(?i)\bjsp[-_ ]?0*([1-9]\d*)\b', subject)):
        issues[int(identifier)].append((int(number), sha, subject))

rows = {}
for row in catalog.splitlines():
    if not row.startswith('| JSP-'):
        continue
    _, code, name, status, lean, eligible, *_ = [field.strip() for field in row.split('|')]
    if status == 'Solved' and lean == 'No':
        number = int(code[4:])
        rows[number] = {'title': name.split(']')[0][1:], 'eligible': eligible,
                        'mentions': sorted(issues[number])}

summary = {'number_of_pr_head_refs': len(heads),
           'distinct_tip_commits': len({row.split()[0] for row in heads}),
           'catalog_sha': catalog_sha,
           'ref_snapshot_sha256':hashlib.sha256((here/'pr-heads.tsv').read_bytes()).hexdigest(),
           'solved_lean_no':len(rows), 'no_tip_id_mention':[n for n,row in rows.items() if not row['mentions']],
           'ids_mentioned_count':sum(bool(row['mentions']) for row in rows.values()),
           'assigned_400_699':sum(400<=n<=699 for n in rows)}
args.out.write_text(json.dumps({'summary':summary, 'rows':rows}, indent=2)+'\n')
print(json.dumps(summary))
