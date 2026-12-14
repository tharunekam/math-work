"""Compile the exact row640 segmented proof with preserved bounded receipts.

The generated cursor trace is only a witness. Every segment and original
contract is established by Lean's kernel before this driver reports success.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--workspace', type=Path, required=True)
    parser.add_argument('--attempt', required=True)
    parser.add_argument('--start', default='Initial')
    args = parser.parse_args()
    if not args.attempt.replace('-', '').isalnum():
        parser.error('Use a simple, unique attempt label.')
    workspace = args.workspace.resolve()
    source_root = workspace / 'e1052'
    runtime = workspace / 'e1052-runtime'
    source_dir = source_root / 'lemmas/E1052Session3beb/Row640'
    evidence = source_root / 'verification/erdos1052/session-3beb/rows631-634-640/row640'
    build_dir = runtime / 'lemmas/E1052Session3beb/Row640'
    build_dir.mkdir(parents=True, exist_ok=True)
    modules = ['Data', 'Initial'] + [f'Segment{i:03d}' for i in range(20)] + ['Assembly', 'Contracts']
    if args.start not in modules:
        parser.error('Unknown starting module.')
    records = []
    for module in modules[modules.index(args.start):]:
        source = evidence / 'Contracts.lean' if module == 'Contracts' else source_dir / (module + '.lean')
        prefix = evidence / 'logs' / f'{module}-compile-{args.attempt}'
        command = [sys.executable, str(runtime / 'run_bounded.py'),
                   '--cwd', str(source_root), '--prefix', str(prefix),
                   '--lean-path', str(runtime), '--', 'lean', '--json',
                   '-o', str(build_dir / (module + '.olean')),
                   str(source.relative_to(source_root))]
        checked = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        receipt = Path(str(prefix) + '.receipt.json')
        record = {'module': module, 'returncode': checked.returncode,
                  'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                  'receipt_path': str(receipt)}
        if receipt.exists():
            detail = json.loads(receipt.read_text())
            record.update({key: detail[key] for key in
                           ('elapsed_seconds', 'exit_code', 'stopped_by', 'max_sampled_rss_kib')})
        records.append(record)
        print(json.dumps(record), flush=True)
        if checked.returncode:
            print(checked.stdout[-6000:], flush=True)
            break
    output = evidence / f'compile-summary-{args.attempt}.json'
    with output.open('x') as out:
        json.dump({'session_id': 'sess-20261214-0600-3beb', 'records': records,
                   'all_requested_compiles_passed': all(r['returncode'] == 0 for r in records)}, out, indent=2)
        out.write('\n')
    return 0 if all(r['returncode'] == 0 for r in records) else 1


if __name__ == '__main__':
    sys.exit(main())
