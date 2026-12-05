"""Intersect rehashed eight-target Git rows with the complete live number/SHA roster."""
import collections
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
scope = tuple(json.loads((base/'eight-scope.json').read_text())['targets'])
scope_hash = hashlib.sha256(json.dumps(scope).encode()).hexdigest()[:16]
assert len(scope)==len(set(scope))==8
cache = {}
sources = {}
for path in sorted(base.glob('git-native-eight-*.jsonl.gz')):
    try:
        with gzip.open(path,'rt') as f:
            rows = [json.loads(line) for line in f]
    except (OSError, EOFError):
        continue
    for row in rows:
        assert row['scope']==scope_hash and all(re.fullmatch('[0-9a-f]{40}',v) for v in [row['root'],row['revision'],*row['directories'].values()])
        sha = row['revision']
        if sha in cache:
            assert cache[sha]==row
        cache[sha] = row
    sources[path.name]={'rows':len(rows),'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}

main_ref = json.loads((base/'live-canonical-ref.json').read_text())
main_row = cache[main_ref['version']]
canonical = main_row['paths']
report = {'membership_scope':'Only open or merged PR revisions added or moved after the immutable baseline. Zero differences within these rows does not establish absence across the entire roster.', 'scope':scope, 'canonical_ref':main_ref, 'canonical_row':main_row,'native_sources':sources,'membership':{}}
stamp = sys.argv[1] if len(sys.argv)>1 else '1002'
for kind in ('open','merged'):
    membership = base/f'exact-{stamp}-{kind}-deltas.tsv'
    members = [ln.split('\t') for ln in membership.read_text().splitlines()]
    totals = {t:collections.Counter() for t in scope}
    positive = []
    missing = []
    for number, sha in members:
        row = cache.get(sha)
        if not row:
            missing.append([int(number),sha]);continue
        for t in scope:
            eligible = lambda p: p in ('proofs/'+t+'.lean','statements/'+t+'.lean') or re.fullmatch(r'reductions/'+re.escape(t)+r'\.R[0-9]+\.lean',p) is not None
            actual = {p:d for p,d in row['paths'].items() if eligible(p)}
            expected = {p:d for p,d in canonical.items() if eligible(p)}
            dif = [p for p,d in actual.items() if d!=expected.get(p)]
            absent = sorted(set(expected) - set(actual))
            if dif:
                totals[t]['positive_head_difference']+=1
                positive.append({'number':int(number),'version':sha,'target':t,'paths':{p:actual[p] for p in dif}})
            if absent:
                totals[t]['historical_absence']+=1
            if not dif and not absent:
                totals[t]['identical_to_canonical']+=1
    report['membership'][kind]={'source':membership.name,'source_sha256':hashlib.sha256(membership.read_bytes()).hexdigest(),'members':len(members),'verified_pairs':len(members)-len(missing),'missing':missing,'per_target_counts':totals,'positive':positive}
output=base/f'eight-current-{stamp}-coverage.json'; output.write_text(json.dumps(report,indent=2)+'\n');print({k:(v['members'],v['verified_pairs'],len(v['positive'])) for k,v in report['membership'].items()},hashlib.sha256(output.read_bytes()).hexdigest())
