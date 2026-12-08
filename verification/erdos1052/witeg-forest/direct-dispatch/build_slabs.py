"""Elaborate the Lean certificates and independently replay their declarations."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import threading
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target')
    parser.add_argument('--jobs', type=int, default=2)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--only-build', action='store_true')
    mode.add_argument('--only-replay', action='store_true')
    parser.add_argument('--fresh', action='store_true',
                        help='Also replay every transitive import into a fresh environment once.')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    groups = json.loads(Path(args.target + '.json').read_text())
    log = Path(args.target + '-commands.jsonl')
    lock = threading.Lock()

    def run(plan):
        module, command = plan
        start = time.monotonic()
        result = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        row = dict(module=module, command=command, exit_code=result.returncode,
                   seconds=round(time.monotonic() - start, 3), stdout=result.stdout,
                   source_sha256=hashlib.sha256(Path(module + '.lean').read_bytes()).hexdigest())
        with lock:
            with log.open('a') as dest:
                dest.write(json.dumps(row) + '\n')
            print(module, command[0], row['seconds'], result.returncode, result.stdout[:1000], flush=True)
        return result.returncode

    def run_group(plans):
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            statuses = list(pool.map(run, plans))
        if any(statuses):
            raise SystemExit(1)

    if not args.only_replay:
        for group in groups:
            run_group((module, ['lean', '-j1', '-s', '65536', '-DElab.async=false',
                                '-DwarningAsError=true', '-o', module+'.olean', module+'.lean'])
                      for module in group)
    if not args.only_build:
        run_group((module, ['leanchecker', '-v', module]) for group in groups for module in group)
    if args.fresh:
        run_group([(args.target, ['leanchecker', '--fresh', args.target])])


if __name__ == '__main__':
    main()
