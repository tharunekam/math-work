"""Archive an exact partial-search frontier without calling it a full proof.

Session sess-20261211-2255-82f0. Input records may be written concurrently;
incomplete JSON records are omitted and remain OPEN in the reconstructed tree.
Moment diagnostics are reproducible and omitted; all certificate/branch data
and exact signed path assumptions are retained. No source or proof is mutated.
"""
from pathlib import Path
from fractions import Fraction as F
from datetime import datetime, timezone
import argparse
import gzip
import hashlib
import json
import subprocess


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--nodes', required=True, type=Path)
    parser.add_argument('--output-dir', required=True, type=Path)
    parser.add_argument('--source-commit', required=True)
    args = parser.parse_args()
    records, skipped, table = [], [], {}
    for path in sorted(args.nodes.glob('*.json')):
        raw = path.read_bytes()
        try:
            value = json.loads(raw)
        except (json.JSONDecodeError, UnicodeDecodeError):
            skipped.append(path.name)
            continue
        assert value['alpha'] == '2/5'
        signed_path = value['path']
        assert all(len(a) == 13 and all(type(x) is int for x in a) for a, _ in signed_path)
        key = tuple((tuple(a), str(F(b))) for a, b in signed_path)
        selected = {k: v for k, v in value.items() if k not in ('moment', 'adjacency', 'target')}
        selected['source_record_sha256'] = hashlib.sha256(raw).hexdigest()
        selected['source_record_filename'] = path.name
        assert key not in table
        table[key] = selected
        records.append(selected)
    frontiers = []

    def walk(key):
        record = table.get(key)
        if record is None:
            path = [[list(a), b] for a, b in key]
            digest = hashlib.sha256(json.dumps(path, separators=(',', ':')).encode()).hexdigest()
            frontiers.append({'id': 'cell-'+digest[:12], 'status': 'OPEN', 'signed_path': path})
            return ['OPEN', digest[:12]]
        if 'tree' in record:
            assert record['tree'][0] in ('r', 'q')
            return ['candidate_leaf', record['source_record_filename']]
        a, b = record['split']
        return ['b', a, b, walk(key+((tuple(a), str(F(b))),)),
                walk(key+((tuple(-x for x in a), str(-F(b))),))]

    skeleton = walk(())
    stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    root = Path.cwd()
    prefix = 'verification/erdos128/session-82f0/search/'
    source_bindings = []
    for filename in ('complete_candidates.py', 'recursive_complete.py', 'recursive_sos.py'):
        relative = prefix+filename
        frozen = subprocess.run(['git', 'show', args.source_commit+':'+relative],
                                check=True, stdout=subprocess.PIPE).stdout
        assert frozen == (root/relative).read_bytes()
        source_bindings.append({'path': relative, 'bytes': len(frozen),
                                'sha256': hashlib.sha256(frozen).hexdigest()})
    payload = {
        'schema_version': 1, 'kind': 'PARTIAL_SEARCH_WITH_OPEN_FRONTIER',
        'session_id': 'sess-20261211-2255-82f0', 'created_at_utc': stamp,
        'alpha': '2/5', 'mask': 24574, 'heavy': [1,2,3,4,5,6,7,9], 'orientation': [],
        'source_commit': args.source_commit, 'source_bindings': source_bindings,
        'split_mode': 'dual-capacity', 'max_depth': 64, 'node_limit': 2000,
        'skeleton': skeleton, 'frontiers': frontiers, 'records': records,
        'skipped_incomplete_records': skipped,
        'full_theorem_proved': False, 'lean_acceptance': False,
        'interpretation': 'Candidate closed cells and exact remaining assumptions only. '
                          'No full-domain certificate or Lean acceptance is claimed.'}
    raw = json.dumps(payload, separators=(',', ':'), sort_keys=True).encode()
    compressed = gzip.compress(raw, mtime=0)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    output = args.output_dir/('partial-2-5-priced-'+stamp+'.json.gz')
    output.write_bytes(compressed)
    summary = {
        k: payload[k] for k in ('kind', 'session_id', 'created_at_utc', 'source_commit',
                                'source_bindings', 'full_theorem_proved', 'lean_acceptance')}
    summary.update(archive=output.name, archive_bytes=len(compressed),
                   archive_sha256=hashlib.sha256(compressed).hexdigest(),
                   decoded_bytes=len(raw), decoded_sha256=hashlib.sha256(raw).hexdigest(),
                   candidate_leaves=sum('tree' in r for r in records), records=len(records),
                   open_frontiers=frontiers, skipped_incomplete_records=skipped)
    manifest = output.with_suffix('').with_suffix('.manifest.json')
    manifest.write_text(json.dumps(summary, indent=2)+'\n')
    print(json.dumps({k: v for k, v in summary.items() if k not in ('open_frontiers', 'source_bindings')}
                     | {'open_frontier_count': len(frontiers), 'manifest': str(manifest)}))


if __name__ == '__main__':
    main()
