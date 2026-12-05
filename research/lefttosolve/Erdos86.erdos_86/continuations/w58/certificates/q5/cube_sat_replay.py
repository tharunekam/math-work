"""Construct a fixed-empty cube CNF and verify a CaDiCaL RUP trace in memory.

Example: python3 cube_sat_replay.py 5 56 --cadical /path/to/cadical
The solver must support textual LRAT with proof output to stdout. UNKNOWN and
SAT produce different exit statuses from the successful UNSAT replay.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def cube_encoding(dimension, target):
    edges = [(v, v | (1 << i)) for i in range(dimension)
             for v in range(1 << dimension) if not (v >> i) & 1]
    indices = {edge: k for k, edge in enumerate(edges, 1)}
    clauses = []
    for i, j in combinations(range(dimension), 2):
        for v in range(1 << dimension):
            if v & ((1 << i) | (1 << j)):
                continue
            a, b = v | (1 << i), v | (1 << j)
            c = a | b
            square = [indices[e] for e in [(v, a), (v, b), (a, c), (b, c)]]
            clauses.append(square)
            if (i, j, v) == (0, 1, 0):
                clauses.extend([[x] for x in square])
    limit = len(edges) - target + 1
    previous = {}
    variables = len(edges)
    for vertex in range(1, len(edges) + 1):
        current = {}
        for threshold in range(1, min(vertex, limit) + 1):
            variables += 1
            current[threshold] = variables
            if threshold in previous:
                clauses.append([-previous[threshold], variables])
            if threshold == 1:
                clauses.append([-vertex, variables])
            else:
                clauses.append([-vertex, -previous[threshold-1], variables])
        previous = current
    clauses.append([-previous[limit]])
    return variables, clauses


def dimacs(variables, clauses):
    body = ''.join(' '.join(map(str, row)) + ' 0\n' for row in clauses)
    return (f'p cnf {variables} {len(clauses)}\n' + body).encode('ascii')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(clauses, stream):
    live = {i: row for i, row in enumerate(clauses, 1)}
    previous = len(live)
    digest = sha256()
    total = additions = deletions = 0
    last = None
    for line in stream:
        if not line[:1].isdigit():
            continue
        digest.update(line)
        total += len(line)
        words = line.split()
        label = int(words[0])
        require(words[-1] == b'0', f'unterminated action {label}')
        if words[1] == b'd':
            require(label == previous, f'invalid deletion ID {label}')
            for name in words[2:-1]:
                del live[int(name)]
            deletions += 1
            continue
        require(label > previous, f'nonmonotone clause ID {label}')
        previous = label
        split = words.index(b'0', 1)
        asserted = list(map(int, words[1:split]))
        hints = list(map(int, words[split+1:-1]))
        require(hints and min(hints) > 0, f'non-RUP action {label}')
        falsified = set(asserted)
        for pos, name in enumerate(hints):
            clause = live[name]
            require(all(-lit not in falsified for lit in clause), f'satisfied hint {name}')
            remaining = set(clause) - falsified
            if pos + 1 == len(hints):
                require(not remaining, f'final hint {name} has no conflict')
            else:
                require(len(remaining) == 1, f'nonunit hint {name}')
                falsified.add(-remaining.pop())
        live[label] = asserted
        last = asserted
        additions += 1
    return {'final_empty': last == [], 'last_id': previous, 'lrat_bytes': total,
            'lrat_sha256': digest.hexdigest(), 'rup_additions': additions,
            'deletion_actions': deletions}


def run(dimension, target, solver, timeout):
    variables, clauses = cube_encoding(dimension, target)
    content = dimacs(variables, clauses)
    version = subprocess.check_output([solver, '--version'], text=True).strip()
    with TemporaryDirectory() as work:
        path = Path(work) / 'fixed-empty.cnf'
        path.write_bytes(content)
        args = [solver, '--lrat', '--no-binary', '-q', '-t', str(timeout), str(path), '-']
        with subprocess.Popen(args, stdout=subprocess.PIPE) as process:
            receipt = replay(clauses, process.stdout)
        code = process.returncode
    receipt.update(dimension=dimension, target=target, variables=variables,
                   clauses=len(clauses), cnf_sha256=sha256(content).hexdigest(),
                   cadical=version, exit_code=code, time_limit_seconds=timeout)
    if code == 20:
        require(receipt['final_empty'], 'solver returned UNSAT without a refutation')
    return receipt


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('dimension', type=int)
    cli.add_argument('target', type=int)
    cli.add_argument('--cadical', default='cadical')
    cli.add_argument('--seconds', type=int, default=30)
    args = cli.parse_args()
    if not (args.dimension >= 2 and 0 < args.target <= args.dimension * 2**(args.dimension-1)
            and args.seconds > 0):
        cli.error('invalid dimension, edge threshold, or timeout')
    receipt = run(args.dimension, args.target, args.cadical, args.seconds)
    print(json.dumps(receipt, sort_keys=True))
    raise SystemExit(0 if receipt['exit_code'] == 20 else 1)
