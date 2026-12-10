"""Validate retained compiler receipts against their GitHub artifact digests."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import urllib.request
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(item):
    with urllib.request.urlopen(item['download_url'], timeout=90) as response:
        data = response.read()
    archive_digest = digest(data)
    if 'sha256:' + archive_digest != item['digest']:
        raise ValueError('GitHub archive digest mismatch for ' + item['name'])
    checked = []
    incomplete = []
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        names = set(archive.namelist())
        for name in sorted(names):
            if not name.endswith('.json'):
                continue
            receipt = json.loads(archive.read(name))
            if not isinstance(receipt, dict):
                continue
            if receipt.get('status') != 'VERIFIED':
                incomplete.append({'file': name, 'receipt': receipt})
                continue
            prefix = str(Path(name).parent)
            prefix = '' if prefix == '.' else prefix + '/'
            for filename, expected in receipt['objects'].items():
                payload = archive.read(prefix + filename)
                if digest(payload) != expected:
                    raise ValueError('Compiled object digest mismatch for ' + filename)
            stdout_name = prefix + Path(name).stem + '.stdout'
            stdout = archive.read(stdout_name)
            if digest(stdout) != receipt['stdout_sha256']:
                raise ValueError('Compiler stdout digest mismatch for ' + name)
            safe = {'propext', 'Classical.choice', 'Quot.sound'}
            if any(not set(values) <= safe for values in receipt['axioms'].values()):
                raise ValueError('Unapproved axiom in ' + name)
            checked.append({'module': Path(name).stem, 'receipt': receipt,
                            'stdout': stdout.decode('utf-8')})
    return {'id': item['id'], 'name': item['name'], 'digest': item['digest'],
            'run': item['workflow_run'], 'verified_modules': checked,
            'other_receipts': incomplete, 'archive_bytes': len(data)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('downloads', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    entries = json.loads(args.downloads.read_text())
    args.output.mkdir(parents=True, exist_ok=True)
    for entry in entries:
        path = args.output / (str(entry['id']) + '.json')
        result = audit(entry)
        path.write_text(json.dumps(result, indent=2) + '\n')
        print(entry['name'], 'verified', len(result['verified_modules']), flush=True)


if __name__ == '__main__':
    main()
