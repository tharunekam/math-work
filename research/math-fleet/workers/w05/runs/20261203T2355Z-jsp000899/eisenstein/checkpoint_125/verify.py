"""Check a complete Eisenstein point configuration using integer arithmetic."""
import argparse
import itertools
import json

def audit(points):
    if len(set(points)) != len(points):
        raise ValueError("The point list contains duplicate coordinates.")
    lengths = set()
    for (x, y), (u, v) in itertools.combinations(points, 2):
        a, b = x-u, y-v
        lengths.add(a*a + a*b + b*b)
    degeneracies = []
    for p, q, r in itertools.combinations(points, 3):
        if (p[0]-r[0])*(q[1]-r[1]) == (q[0]-r[0])*(p[1]-r[1]):
            degeneracies.append((p, q, r))
    return {
        "points": len(points),
        "pairs": len(points)*(len(points)-1)//2,
        "triples": len(points)*(len(points)-1)*(len(points)-2)//6,
        "distinct_squared_lengths": sorted(lengths),
        "collinear_triples": degeneracies,
        "is_counterexample": not degeneracies and len(lengths) < len(points)//2,
    }

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('points', nargs='+', help='integer lattice coordinates x,y')
    args = parser.parse_args()
    print(json.dumps(audit([tuple(map(int, p.split(','))) for p in args.points]), indent=2))
