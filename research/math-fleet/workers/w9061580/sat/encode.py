"""Exact unsymmetrized finite negation of the frozen Erdos107 H1."""

from itertools import combinations
from pathlib import Path
import sys


def encode(n):
    triples = list(combinations(range(n), 3))
    quadruples = list(combinations(range(n), 4))
    orientations = {triple: i + 1 for i, triple in enumerate(triples)}
    endpoints = sorted({(a, d) for a, _, _, d in quadruples})
    joined = {pair: len(triples) + i + 1 for i, pair in enumerate(endpoints)}
    clauses = []
    for quad in quadruples:
        packet = [orientations[t] for t in combinations(quad, 3)]
        for x, y, z in combinations(packet, 3):
            # An ordered 4-packet is a single-step binary sequence iff
            # it has no possibly nonconsecutive 010 or 101 subsequence.
            clauses.extend([[x, -y, z], [-x, y, -z]])
        a, b, c, d = quad
        x, y = orientations[a, b, c], orientations[b, c, d]
        u = joined[a, d]
        # A cup from a to d forces u, and a cap from a to d forces not-u.
        clauses.extend([[-x, -y, u], [x, y, -u]])
    for a, b, c, d, e in combinations(range(n), 5):
        chain = [orientations[a, b, c], orientations[b, c, d], orientations[c, d, e]]
        clauses.extend([chain, [-lit for lit in chain]])
    return len(triples) + len(endpoints), clauses


def write_instance(path, n):
    variables, clauses = encode(n)
    with path.open("w") as stream:
        print(f"p cnf {variables} {len(clauses)}", file=stream)
        for clause in clauses:
            print(*clause, 0, file=stream)
    print(n, variables, len(clauses), path, flush=True)


if __name__ == "__main__":
    directory = Path(__file__).parent
    for arg in sys.argv[1:] or ["14", "15"]:
        n = int(arg)
        write_instance(directory / f"h1-{n}.cnf", n)
