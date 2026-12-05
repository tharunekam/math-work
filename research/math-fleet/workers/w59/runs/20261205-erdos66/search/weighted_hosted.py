"""Run the weighted finite search and publish only independently checked advances."""
import json
import subprocess
import sys
import time

import experiment


def main():
    plan = json.loads((experiment.search / 'weighted-run.json').read_text())
    if plan.get('strategy') == 'lookahead':
        command = [sys.executable, '-u', str(experiment.search / 'hosted_lookahead.py'),
                   'run', '--budget', str(plan['seconds']), '--target', str(plan['target']),
                   '--trial-seconds', str(plan['trial_seconds']), '--jobs', str(plan['jobs']),
                   '--refresh-seconds', str(plan['refresh_seconds']), '--seed', str(plan['seed'])]
        subprocess.run(command, check=True)
        return
    deadline = time.monotonic() + plan['seconds']
    binary = experiment.work / 'weighted-frontier'
    subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                    str(experiment.search / 'weighted_frontier.cc'), '-o', str(binary)], check=True)
    round_number = 0
    while time.monotonic() < deadline:
        experiment.refresh()
        start = experiment.best_global()
        if experiment.horizon(start) >= plan['target']:
            break
        experiment.checked(start)
        output = experiment.work / f'weighted-{round_number}.json'
        budget = max(1, min(plan['round_seconds'], int(deadline - time.monotonic())))
        command = [sys.executable, '-u', str(experiment.search / 'weighted_frontier.py'),
                   'extend', str(start), str(output), '--binary', str(binary),
                   '--fixed-below', '0', '--target', str(plan['target']),
                   '--budget', str(budget), '--seconds', str(plan['trial_seconds']),
                   '--seed', str(plan['seed'] + round_number)]
        print(' '.join(command), flush=True)
        with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                print(line, end='', flush=True)
                if line.startswith('Verified every row '):
                    experiment.publish_improvements(output, None)
            if proc.wait():
                raise RuntimeError(f'Weighted search exited {proc.returncode}')
        experiment.publish_improvements(output, None, force=True)
        round_number += 1
    experiment.refresh()
    print(f'Largest independently verified horizon: {experiment.horizon(experiment.best_global())}')


if __name__ == '__main__':
    main()
