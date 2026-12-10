"""Regenerate original module digests and enumerate unfinished verification work.

The original capsule scripts supply every Lean source. Only their destination
writes are redirected into digest records, limiting temporary disk usage.
"""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sources', type=Path)
    parser.add_argument('receipts', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--masks', nargs='*', type=int)
    args = parser.parse_args()
    args.sources = args.sources.resolve()
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(args.sources))
    import program_shards

    accepted = {}
    artifact_refs = {}
    for path in sorted(args.receipts.glob('*.json')):
        artifact = json.loads(path.read_text())
        for row in artifact['verified_modules']:
            module = row['module']
            if module in accepted and accepted[module] != row['receipt']:
                raise ValueError('Conflicting receipt for ' + module)
            accepted[module] = row['receipt']
            artifact_refs[module] = artifact['id']
    (args.output / 'accepted-modules.json').write_text(json.dumps(accepted, indent=2) + '\n')

    solver = args.output / 'original-search'
    subprocess.run(['c++', '-std=c++17', '-O3', str(args.sources / 'sym_search.cpp'), '-o', str(solver)], check=True)
    cases = json.loads((args.sources / 'sym-enumeration.json').read_text())['cases']
    cases.sort(key=lambda case: case['nodes'])
    results = []
    original_write_bytes = Path.write_bytes
    original_write_text = Path.write_text
    for fixture in cases:
        mask = fixture['mask']
        if args.masks and mask not in args.masks:
            continue
        start = time.monotonic()
        root = args.output / ('mask-' + str(mask))
        root.mkdir(exist_ok=True)
        prefix = root / 'trace'
        tokens = prefix.with_suffix('.tokens')
        if tokens.exists():
            raise ValueError('Unexpected preexisting FIFO ' + str(tokens))
        os.mkfifo(tokens)
        source_digests = {}

        def write_bytes(path, content):
            if path.parent == root / 'generated' and path.suffix == '.lean':
                source_digests[path.stem] = hashlib.sha256(content).hexdigest()
                return len(content)
            return original_write_bytes(path, content)

        def write_text(path, content, *params, **kwargs):
            if path == root / 'generated' / 'index.json':
                with gzip.open(root / 'original-index.json.gz', 'wt') as stream:
                    stream.write(content)
                return len(content)
            return original_write_text(path, content, *params, **kwargs)

        process = subprocess.Popen([str(solver), str(mask), '0', str(prefix)], stdout=subprocess.PIPE, text=True)
        Path.write_bytes = write_bytes
        Path.write_text = write_text
        try:
            index = program_shards.generate(mask, tokens, args.sources / 'ClassifierSym.lean', root / 'generated', 255, 4096)
        finally:
            Path.write_bytes = original_write_bytes
            Path.write_text = original_write_text
            tokens.unlink()
        raw, _ = process.communicate(timeout=30)
        if process.returncode:
            raise ValueError('Failed original search for ' + str(mask))
        counts = json.loads(raw)
        for field in ('nodes', 'dead', 'models', 'sym_splits', 'depth'):
            if counts[field] != fixture[field]:
                raise ValueError('Changed search count for ' + str(mask) + ' ' + field)
        if not counts['complete']:
            raise ValueError('Incomplete tree for ' + str(mask))
        rows = index['bundles'] + index['join_modules'] + [index['join']]
        verified = []
        for row in rows:
            name = row['module']
            if source_digests[name] != row['sha256']:
                raise ValueError('Generator digest mismatch for ' + name)
            if name in accepted:
                if accepted[name]['source_sha256'] != row['sha256']:
                    raise ValueError('Accepted source differs from original generator for ' + name)
                verified.append(name)
        remaining = [row['module'] for row in index['bundles'] if row['module'] not in accepted]
        record = {'mask': mask, 'counts': counts, 'bundles': len(index['bundles']),
                  'joins': len(index['join_modules']) + 1, 'verified_source_modules': verified,
                  'remaining_bundles': remaining, 'completed_mask': index['join']['module'] in accepted,
                  'source_regeneration_seconds': round(time.monotonic() - start, 3)}
        (root / 'summary.json').write_text(json.dumps(record, indent=2) + '\n')
        results.append(record)
        (args.output / 'census.json').write_text(json.dumps(results, indent=2) + '\n')
        print(mask, 'accepted', len(verified), 'bundles', len(index['bundles']), 'remaining', len(remaining), flush=True)


if __name__ == '__main__':
    main()
