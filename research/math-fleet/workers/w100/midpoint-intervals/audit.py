"""Check each finite spectral certificate in its own pinned Lean process."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

EXPECTED_LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
STANDARD = '[propext, Classical.choice, Quot.sound]'


def audit(executable, directory, prefix):
    version = subprocess.check_output([executable, '--version'], text=True).strip()
    if EXPECTED_LEAN not in version:
        raise ValueError(f'Expected the catalog Lean compiler; got {version}')
    results = []
    for case in range(1, 10):
        source = directory / f'{prefix}Case{case}.lean'
        log = directory / f'{prefix}Case{case}.log'
        with log.open('w') as output:
            status = subprocess.run([executable, '-j1', str(source)], stdout=output,
                                    stderr=subprocess.STDOUT, check=False).returncode
        lines = log.read_text().splitlines()
        expected = 8 if prefix == 'Audit' else 1
        if status or len(lines) != expected or any(not line.endswith(STANDARD) for line in lines):
            raise RuntimeError(f'Unexpected kernel result for {source}; see {log}')
        results.append({'case':case, 'sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                        'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest(),
                        'axiom_reports':len(lines)})
    record = {'lean':version, 'case_family':prefix, 'checks':results}
    (directory/f'{prefix.lower()}-receipt.json').write_text(json.dumps(record,indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean')
    parser.add_argument('directory',type=Path)
    parser.add_argument('case_family',choices=['Audit','Sign'])
    args = parser.parse_args()
    audit(args.lean, args.directory, args.case_family)
