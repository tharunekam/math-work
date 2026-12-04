"""Freeze a stopped v9 batch, exact frontier evidence, and publication manifest."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import shutil
import tarfile

BASE = Path(__file__).resolve().parent
RUN = BASE.parent
DATA = BASE / 'runs_v9/high_1155_100k'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--expected-entered', type=int, required=True)
    args = parser.parse_args()
    cp_bytes = (DATA / 'checkpoint.json').read_bytes()
    cp = json.loads(cp_bytes)
    count = cp['entered_nodes']
    assert count == args.expected_entered
    assert cp['status'] in ('CHECKPOINTED_INCOMPLETE', 'COMPLETE_UNVERIFIED')
    rows = []
    for chunk in cp['sealed_chunks']:
        p = DATA / 'chunks' / chunk['file']
        assert digest(p) == chunk['sha256']
        rows += [json.loads(line) for line in p.read_text().splitlines()]
    assert len(rows) == cp['closed_nodes']
    active = sum(bool(f['initialized']) for f in cp['frames'])
    assert active + cp['closed_nodes'] == count
    selected = []
    for row in sorted(rows, key=lambda n: n['subtree_nodes'], reverse=True):
        if all(row['id'] + row['subtree_nodes'] <= s['id'] or
               s['id'] + s['subtree_nodes'] <= row['id'] for s in selected):
            selected.append(row)
            if len(selected) == 12:
                break
    zero = sum(n['U'] == n['N'] for n in rows)
    largest_exponent = max((n.get('cutoff_exponent', 0) for n in rows), default=0)
    largest_mantissa = max((n.get('cutoff_mantissa', 0) for n in rows), default=0)
    assert largest_exponent < 64 and largest_mantissa < 256
    bits = zero + 15 * (len(rows) - zero)
    frontier = {
        'scope': 'Exact unverified-search frontier; no extrapolated completion estimate',
        'entered_nodes': count, 'closed_nodes': cp['closed_nodes'],
        'active_entered_frames': active, 'queued_unentered_frames': len(cp['frames']) - active,
        'root_completed': cp['root_result'] is not None,
        'root_child_completed_count': len(cp['frames'][0].get('children', [])) if cp['frames'] else None,
        'pending_prime_path': [f['incoming_prime'] for f in cp['frames'][1:]],
        'shallow_frames': [{k: f.get(k) for k in ('id', 'X', 'N', 'U', 'V', 'initialized',
                                                'candidates', 'next_child', 'children')}
                           for f in cp['frames'][:10]],
        'largest_disjoint_complete_subtrees': [{k: n[k] for k in ('id', 'parent', 'incoming_prime',
                                                                 'N', 'subtree_nodes', 'height')}
                                                for n in selected],
        'packing_layout_estimate_only': {
            'assumption': 'Implicit children; zero delta costs one bit, positive delta costs one tag plus 8 mantissa and 6 exponent bits',
            'zero_delta_nodes': zero, 'nonzero_delta_nodes': len(rows) - zero,
            'max_exponent': largest_exponent, 'max_mantissa': largest_mantissa,
            'payload_bits': bits, 'decimal_payload_digits_upper': math.ceil((bits + 1) * 30103 / 100000) + 1,
            'implementation_and_kernel_check_complete': False,
        },
        'progress': json.loads((DATA / 'progress.json').read_text()),
    }
    fp = BASE / f'v9_{count}.frontier.json'
    archive = BASE / f'v9_high_{count}.tar.gz'
    manifest_path = BASE / f'v9_{count}.manifest.json'
    batch_copy = BASE / f'v9_{count}.batch_receipts.jsonl'
    assert not any(p.exists() for p in (fp, archive, manifest_path, batch_copy))
    fp.write_text(json.dumps(frontier, indent=2) + '\n')
    shutil.copyfile(BASE / 'v9_guarded_batches.receipts.jsonl', batch_copy)
    files = [p for p in sorted(DATA.rglob('*')) if p.is_file()]
    members = [{'path': str(p.relative_to(RUN)), 'bytes': p.stat().st_size, 'sha256': digest(p)} for p in files]
    with tarfile.open(archive, 'w:gz', compresslevel=6) as tf:
        for p in files:
            tf.add(p, arcname=str(p.relative_to(RUN)), recursive=False)
    assert (DATA / 'checkpoint.json').read_bytes() == cp_bytes, 'Batch changed while snapshotting'
    names = ['generator/durable_sharp_v9_residue.py', 'generator/generate_residue_potentials.py',
             'generator/residue_potentials.json', 'generator/residue_potential_comparison.py',
             'generator/residue_potential_comparison.json', 'generator/residue1155_integer_certificate.json',
             'generator/run_v9_guarded_batch.py', 'generator/snapshot_v9_checkpoint.py',
             'generator/v9_profile_35866.pstats', 'generator/v9_profile_35866.txt',
             'generator/v9_profile_35866.receipt.json', 'research/GlobalResiduePotential.md',
             'research/QuantizedCutoffOptimization.md', str(fp.relative_to(RUN)),
             str(batch_copy.relative_to(RUN)), str(archive.relative_to(RUN))]
    manifest = {'status': cp['status'] + '_NOT_LEAN_VERIFIED', 'snapshot_entered_nodes': count,
                'config': cp['config'], 'archive_members': members,
                'durable_files': [{'path': n, 'bytes': (RUN / n).stat().st_size,
                                   'sha256': digest(RUN / n)} for n in names]}
    manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps({'manifest': str(manifest_path), 'manifest_sha256': digest(manifest_path),
                      'archive_bytes': archive.stat().st_size, 'frontier': frontier}, indent=2))


if __name__ == '__main__':
    main()
