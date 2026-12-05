"""Run one complete next-orbit sweep for each selected 1-based surviving child."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def host_digest(hosts):
    return digest(json.dumps(hosts, sort_keys=True, separators=(',', ':')).encode())


def exhaustive(receipt):
    return (receipt['enumeration_exhausted'] is True
            and receipt['signed_placements_checked'] == receipt['signed_placements'] == len(receipt['witnesses'])
            and len(receipt['survivors']) == receipt['outcomes'].get('survived:0', 0)
            and sum(receipt['outcomes'].values()) == receipt['signed_placements'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--parent', type=Path, required=True)
    p.add_argument('--children', type=int, nargs='+', required=True)
    p.add_argument('--checker', type=Path, required=True)
    p.add_argument('--out-dir', type=Path, required=True)
    p.add_argument('--verify-prefix', nargs=2, metavar=('CHILD','FILE'),
                   help='Compare a reconstructed child against a previously saved host assignment')
    args = p.parse_args()
    parent_data = args.parent.read_bytes()
    parent = json.loads(parent_data)
    if not exhaustive(parent):
        p.error('The parent must be a completed one-orbit enumeration')
    if len(set(args.children)) != len(args.children):
        p.error('Each requested child number must occur only once')
    def prefix(number):
        if not 1 <= number <= len(parent['survivors']):
            p.error(f'Child {number} is outside the parent survivor list')
        return parent['input_hosts'] + [parent['survivors'][number-1]['host']]
    choices = [(number, prefix(number)) for number in args.children]
    validated = None
    if args.verify_prefix:
        number, reference = int(args.verify_prefix[0]), Path(args.verify_prefix[1])
        data = reference.read_bytes()
        prior = json.loads(data)
        if (parent['sample_sha256'] != prior['sample_sha256']
                or prior['sample_index'] != parent['sample_index'] or prior['hosts'] != prefix(number)):
            p.error('The reconstructed child differs from the reference host assignment')
        validated = {'child_1_based':number,'reference':reference.name,
                     'reference_sha256':digest(data),'prefix_sha256':host_digest(prior['hosts'])}
        print(f'Child {number} matches {reference.name} ({validated["prefix_sha256"]})', flush=True)
    parent_hash = digest(parent_data)
    checker = args.checker.resolve()
    checker_hash = digest(checker.read_bytes())
    args.out_dir.mkdir(parents=True,exist_ok=True)
    from_dir = args.out_dir.resolve()
    for number,hosts in choices:
        out = from_dir / f'{args.parent.stem}-child-{number:02d}.json'
        identity = {'parent':args.parent.name,'parent_sha256':parent_hash,
                    'child_1_based':number,'prefix_sha256':host_digest(hosts)}
        if out.exists():
            saved = json.loads(out.read_bytes())
            if (saved.get('child_enumeration',{}).get('identity') != identity or not exhaustive(saved)
                    or saved['input_hosts'] != hosts or saved['checker_sha256'] != checker_hash):
                raise ValueError(f'Existing receipt does not match the selected child and checker: {out}')
            print(f'Child {number} already verified at {out.name}', flush=True)
            continue
        with tempfile.TemporaryDirectory(prefix='.bose-child-',dir=from_dir) as temp:
            staging = Path(temp)
            frozen = staging/'prefix.json'
            full = staging/'full.json'
            frozen.write_text(json.dumps({'sample_index':parent['sample_index'],'hosts':hosts}))
            start = monotonic()
            subprocess.run([sys.executable,str(ROOT/'screen-one-bose-orbit.py'),'--sample',
                str(parent['sample_index']),'--hosts',str(frozen),'--checker',str(checker),
                '--output',str(full)],check=True)
            child = json.loads(full.read_bytes())
            if (not exhaustive(child) or child['input_hosts'] != hosts or child['survivor_limit'] != 0
                    or child['sample_sha256'] != parent['sample_sha256']
                    or child['checker_sha256'] != checker_hash):
                raise ValueError(f'Incomplete or mismatched child {number} receipt')
            child['child_enumeration'] = {'identity':identity, 'validated_parent_prefix':validated}
            full.write_text(json.dumps(child,separators=(',',':'))+'\n')
            full.replace(out)
            print(f"Child {number}, orbit {child['selected_orbit_zero_based']}, "
                  f"{child['signed_placements']} placements, {len(child['survivors'])} survivors, "
                  f"{monotonic()-start:.1f}s, {out.name}", flush=True)


if __name__ == '__main__':
    main()
