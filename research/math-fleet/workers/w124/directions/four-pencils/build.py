"""Build four disjoint signed planes on a 66-direction packing."""
from itertools import combinations
from pathlib import Path
import argparse
import json


def read_blocks(path):
    return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]


def write_rows(path, rows):
    path.write_text(''.join(' '.join(map(str, row)) + '\n' for row in rows))


def develop(bases):
    def shift(p, t):
        return 66 if p == 66 else 1 + 13 * ((p - 1) // 13) + (p - 1 + t) % 13
    return [tuple(sorted(shift(p,t) for p in row)) for row in bases for t in range(13)]


def materialize(directions, template, directory):
    directory.mkdir(parents=True, exist_ok=True)
    x, y = set(range(1,14)), set(range(14,27))
    sign_x = {d: int((d - 1) % 13 in {1,3,4,9,10,12}) for d in x}
    sign_y = {d: int((d - 14) % 13 in {0,1,3,7,8,9}) for d in y}
    sigma = {**sign_x, **sign_y}
    def label(d, s):
        return 2*d - 1 + s
    lines = {(0, label(d,0), label(d,1)) for d in range(1,67)}
    planes = []
    for row in directions:
        block = set(row)
        projected = next((sorted(block & section) for section in [x,y] if len(block & section) == 3), [])
        order = projected + sorted(block - set(projected))
        def ambient(k):
            if k == 12:
                return 0
            d = order[k // 2]
            return label(d, (k % 2) ^ sigma.get(d,0))
        lines.update(tuple(sorted(ambient(k) for k in triple)) for triple in template)
        planes.append(tuple(sorted({0} | {label(d,s) for d in row for s in (0,1)})))
    lifts = [tuple(sorted(label(d,sigma[d] ^ sign) for d in section))
             for section in [x,y] for sign in (0,1)]
    write_rows(directory/'directions.txt', directions)
    write_rows(directory/'ambient-lines.txt', sorted(lines))
    write_rows(directory/'root-planes.txt', sorted(planes))
    write_rows(directory/'external-planes.txt', lifts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('base', type=Path)
    parser.add_argument('template', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--materialized', action='store_true')
    args = parser.parse_args()
    data = read_blocks(args.base)
    directions = data if args.materialized else develop(data)
    template = json.loads(args.template.read_text())['templates']['3']
    materialize(directions, template, args.out)
