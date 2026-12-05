"""Replay the three-plane obstruction to D(1297)=1996 on specimen 323."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import zlib

SHORT = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain'
SHARDS = [
    (0, '3776ba3becfdbb43f81dcdccdd1427c2035f05c3'),
    (1160, 'f5e8c8110fac497d027d775e7f366fdac82091be'),
    (2320, 'ab8689f806e64a5c3b5a5bd8e09a9af618d7be5a'),
]
EXPECTED = '03c5cb7e47af1ee99c6761d631cb1a29549ada0f831f327e3fc7081f9ea874f5'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def plus(x, y):
    value, place = 0, 1
    for _ in range(7):
        value += ((x % 3 + y % 3) % 3) * place
        x, y, place = x // 3, y // 3, place * 3
    return value


def minus(x, y):
    return plus(x, plus(y, y))


def run(flags):
    digest = sha256(flags).hexdigest()
    require(len(flags) == 3481 * 2187 and digest == EXPECTED, 'Incorrect physical incidence input')
    facts = {1992: ([0, 355, 672, 1274], []), 5: ([21, 395, 1183], [722]), 4: ([741, 1613], [1423])}
    for fragment, (inside, outside) in facts.items():
        for status, points in [(1, inside), (2, outside)]:
            for point in points:
                require(flags[2187 * fragment + point] == status, (fragment, point, status))
    left = [355, 672, 1274]
    shared = [21, 395, 1183]
    require([plus(q, 722) for q in left] == shared, 'Mismatching common points')
    require(plus(0, 722) == 722, 'Mismatching distinguishing point')
    # Translation is an automorphism. If shared is a line, translating its pair
    # {395, 1183} onto {741, 1613} gives a line in fragment 4 with third 1423.
    translations = sorted({minus(p, q) for p in (741, 1613) for q in shared[1:]})
    witnesses = [v for v in translations if {plus(q, v) for q in shared[1:]} == {741, 1613}]
    require(len(witnesses) == 1 and plus(21, witnesses[0]) == 1423, 'Failed collinearity obstruction')
    return {'conclusion': 'D(1297)=1996 excluded on the scoped translation specimen 323',
            'input_sha256': digest, 'incidence_literals': 11, 'plane_translation': 722,
            'line_translation': witnesses[0], 'fragments': [1992, 5, 4]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--flags', type=Path, help='raw 3481 by 2187 incidence bytes')
    p.add_argument('--repo', type=Path, default=Path('.'), help='local math-work repository containing the pinned blobs')
    args = p.parse_args()
    if args.flags:
        data = args.flags.read_bytes()
    else:
        parts = []
        for start, sha in SHARDS:
            name = f'{SHORT}/model-1996-incidence-{start}.json'
            blob = subprocess.check_output(['git', '-C', str(args.repo), 'show', f'{sha}:{name}'])
            parts.append(zlib.decompress(base64.b64decode(json.loads(blob)['zlib_base64'], validate=True)))
        data = b''.join(parts)
    print(json.dumps(run(data), sort_keys=True))


if __name__ == '__main__':
    main()
