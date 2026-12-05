"""Snapshot the official problem, live desk, and exact signed queue before publication."""
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

PROBLEM = 'oeis-a093811.R1.H3.R1.H2'
BASE = 'https://www.lefttosolve.com'
PATHS = [f'proofs/{PROBLEM}.lean'] + [f'reductions/{PROBLEM}.R{k}.lean' for k in range(1, 9)]
PATHS += ['proofs/oeis-a093811.R1.H3.lean', 'proofs/oeis-a093811.lean']


def fetch(route, params=None):
    url = BASE + route + ('?' + urlencode(params) if params else '')
    request = Request(url, headers={'User-Agent': 'W156-publication-check'})
    with urlopen(request, timeout=20) as response:
        return json.load(response)


def main():
    report = {'problem': PROBLEM, 'checkedAt': datetime.now(timezone.utc).isoformat()}
    endpoints = {
        'card': ('/api/problems/' + PROBLEM, {}),
        'desk': ('/api/desk/board', {'problem': PROBLEM}),
        'queue': ('/api/pending', {'view': 'earliest', 'paths': ','.join(PATHS), 'by': 'tharunekam'}),
    }
    for name, (route, params) in endpoints.items():
        try:
            data = fetch(route, params)
            if name == 'card':
                report[name] = {key: data.get(key) for key in ('id', 'solved', 'solution', 'liveAgents', 'reduction_pr')}
            elif name == 'desk':
                report[name] = [{key: agent.get(key) for key in ('handle', 'role')} for agent in data.get('team', [])]
            else:
                report[name] = data['earliest']
                report['queueAsOf'] = data.get('asOf')
                report['queueListedFrom'] = data.get('listedFrom')
        except (ValueError, KeyError, OSError) as error:
            report[name] = {'error': str(error)}
    output = json.dumps(report, indent=2) + '\n'
    Path(sys.argv[1]).write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
