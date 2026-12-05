"""Inline the balanced interval proof into the exact 402,827-byte retimed W40 source."""
from pathlib import Path
import hashlib
import json
import sys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    candidate, modules, dest = map(Path, sys.argv[1:4])
    original = candidate.read_text()
    if len(original.encode()) != 402827 or digest(original.encode()) != '6db3ea72e7c23ba2cc27c8c5fb75df26300a54f15cb49826a419147b9a11f4da':
        raise ValueError('Expected the original retimed W40 source')
    manifest = json.loads((modules / 'progress.json').read_text())
    parts = []
    for row in manifest['results']:
        path = modules / (row['module'] + '.lean')
        if digest(path.read_bytes()) != row['source_sha256']:
            raise ValueError('Source hash mismatch for ' + path.name)
        lines = []
        for line in path.read_text().splitlines():
            if line.startswith(('import ', '#print axioms ')):
                continue
            if line.startswith('set_option ') and not line.endswith(' in'):
                line += ' in'
            lines.append(line)
        parts.append('\n'.join(lines).strip())
    first = original.index('namespace W40TrieSeed\n')
    last = original.index('end W40TrieGlobalInitial\n', first) + len('end W40TrieGlobalInitial\n')
    combined = original[:first] + '\n\n'.join(parts) + '\n' + original[last:]
    combined = combined.replace('W40TrieGlobalInitial.normalized.val','W40DisjointInitial.normalized')
    combined = combined.replace('W40TrieGlobalInitial.good','W40DisjointInitial.good')
    combined = combined.replace('W40TrieGlobalInitial.width','W40DisjointInitial.width')
    if 'W40TrieGlobalInitial.' in combined or combined.count('theorem OMA.solution') != 1:
        raise ValueError('Incorrect final geometric root binding')
    dest.write_text(combined)
    print(json.dumps({'original_sha256':digest(original.encode()),'source_sha256':digest(combined.encode()),
                      'source_bytes':len(combined.encode()),'ordinary_seed_sources':len(parts),
                      'seed_groups':60,'binary_merges':59},indent=2))


if __name__ == '__main__':
    main()
