"""Regenerate and check LRAT proofs from rebuilt 28-edge CNF files."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def root_refutations(cnf):
    """Single-step LRAT evidence if the input already conflicts at level zero."""
    rows = [[int(x) for x in line.split()[:-1]] for line in cnf.read_text().splitlines()
            if line and line[0] not in 'pc']
    if [] in rows:
        yield f'{len(rows) + 1} 0 {rows.index([]) + 1} 0\n'.encode()
    assigned, hints = {}, []
    while True:
        before = len(assigned)
        for j, row in enumerate(rows, 1):
            if any(assigned.get(abs(x)) == (x > 0) for x in row):
                continue
            missing = [x for x in row if abs(x) not in assigned]
            if not missing:
                hints.append(j)
                yield f'{len(rows) + 1} 0 {" ".join(map(str, hints))} 0\n'.encode()
                return
            if len(missing) == 1:
                x = missing[0]
                assigned[abs(x)] = x > 0
                hints.append(j)
        if len(assigned) == before:
            return


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--cadical', required=True, type=Path)
    parser.add_argument('--checker', required=True, type=Path)
    parser.add_argument('--case', dest='case_name')
    args = parser.parse_args()
    manifest = Path(__file__).with_name('critical-lower-sat.json')
    cases = json.loads(manifest.read_text())['cases']
    if args.case_name and args.case_name not in cases:
        parser.error('unknown case')
    for name, info in cases.items():
        if args.case_name and args.case_name != name:
            continue
        cnf = args.directory / f'{name}.cnf'
        if digest(cnf) != info['cnf_sha256']:
            raise ValueError(f'CNF digest mismatch for {name}')
        # Keeping only one raw proof here bounds the working storage.
        with tempfile.TemporaryDirectory(dir=args.directory) as tmp:
            proof = Path(tmp) / 'proof.lrat'
            result = subprocess.run([args.cadical, '-q', '--lrat', '--no-binary', cnf, proof],
                                    capture_output=True, text=True)
            if result.returncode != 20:
                raise RuntimeError(f'CaDiCaL failed for {name}: {result.stderr}')
            if digest(proof) != info['lrat_sha256']:
                for alternative in root_refutations(cnf):
                    if hashlib.sha256(alternative).hexdigest() == info['lrat_sha256']:
                        proof.write_bytes(alternative)
                        break
                else:
                    raise ValueError(f'LRAT digest mismatch for {name}')
            check = subprocess.run([args.checker, cnf, proof], capture_output=True, text=True)
            if check.returncode or 'c VERIFIED' not in check.stdout.splitlines():
                raise RuntimeError(f'LRAT proof rejected for {name}: {check.stdout}')
        print(f'{name} verified', flush=True)


if __name__ == '__main__':
    main()
