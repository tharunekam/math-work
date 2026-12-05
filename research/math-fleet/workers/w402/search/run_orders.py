"""Run exact order searches and preserve each completed outcome."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--limit', type=int, default=500000000)
    cli.add_argument('--parallel', type=int, default=2)
    cli.add_argument('--first', type=int, default=3)
    cli.add_argument('--last', type=int, default=21)
    cli.add_argument('--output', type=Path, required=True)
    args = cli.parse_args()
    here = Path(__file__).resolve().parent
    source, program = here/'lower_degrees.cpp', here/'lower_degrees'
    subprocess.run(['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Wpedantic', str(source), '-o', str(program)], check=True)
    digest = sha256(source.read_bytes()).hexdigest()
    args.output.mkdir(exist_ok=True, parents=True)
    def one(n):
        run = subprocess.run([str(program), str(n), str(args.limit)], capture_output=True, text=True, check=True)
        result = json.loads(run.stdout)
        assert result['order'] == n and result['status'] in ('exhausted', 'counterexample', 'incomplete')
        result.update(source_sha256=digest, work_limit=args.limit)
        target = args.output / f'order-{n:02}.json'
        output = json.dumps(result, indent=2) + '\n'
        while True:
            temporary = target.with_suffix('.tmp')
            try:
                temporary.write_text(output)
                temporary.replace(target)
                break
            except OSError as exc:
                if exc.errno != 28: raise
                time.sleep(2)
        print(n, result['status'], result['states'], round(result['seconds'], 3), flush=True)
    with ThreadPoolExecutor(args.parallel) as pool:
        list(pool.map(one, range(args.first, args.last+1)))

if __name__ == '__main__':
    main()
