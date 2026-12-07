"""Replay an incident certificate exactly, without LP or a collision library, and pack it."""
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

from port_check import BASE, F, O, Z, add, diff, dot, generate, key, mul, neg, rotate, sgn, sub, vraw, vneg


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def primitive(plane):
    values = [r for coordinate in plane for r in coordinate]
    denominator = math.lcm(*(r.denominator for r in values))
    integral = [int(r * denominator) for r in values]
    common = math.gcd(*integral)
    assert common > 0
    return tuple(n // common for n in integral)


def replay(wfile, certfile, packet):
    geometry = BASE / 'solid-connectors-shapes.json'
    symmetry = BASE / 'golden-icosahedral-symmetry.json'
    w, cert, raw, sym = [json.loads(path.read_text()) for path in (wfile, certfile, geometry, symmetry)]
    k = cert['phiPower']
    assert k >= 0 and cert['allLarger'] and not cert['noPlaneFound'] and not cert['rationalizationFailures']
    assert len(w['vertices']) == 57 and len(w['edges']) == 171
    points = {v['id']: vraw(v['point']) for v in w['vertices']}
    matrices = [tuple(map(vraw, m)) for m in sym['symmetry']['matrices']]
    rays, poses = generate()
    convex_node = set(map(vraw, raw['connectorShape']['vertices']))
    data = {}
    scale = O
    for _ in range(k):
        scale = mul(scale, (F(0), F(1)))
    for name, g in raw['strutGeometries'].items():
        used = sorted({v for f in g['polygons'] for v in f})
        values = list(map(vraw, g['vertices']))
        tip, half = set(g['fullScaleVertices']), set(g['halfScaleVertices'])
        data[name] = [(values[i], F(1) if i in tip else F(1, 2) if i in half else F(0)) for i in used]
    endpoints, stars, sockets = {}, {}, {}
    for e, (a, b) in enumerate(w['edges']):
        for u, v in ((a, b), (b, a)):
            ray = diff(points[v], points[u])
            d = tuple(mul(scale, c) for c in ray)
            direction = key(ray)
            name, socket = rays[direction]
            node_sockets = sockets.setdefault(u, set())
            assert socket not in node_sockets
            node_sockets.add(socket)
            vertices = set()
            for pose_name, matrix, end in poses[direction]:
                assert name == pose_name
                for v0, t0 in data[name]:
                    v1 = rotate(matrices[matrix], v0)
                    t = 1 - t0 if end else t0
                    x = tuple(add(mul((t, F(0)), c), z) for c, z in zip(d, v1))
                    cap = t == 0 and v1 in convex_node
                    vertices.add((x, cap))
            endpoints[u, e] = (d, vertices)
            stars.setdefault(u, []).append(e)
    assert sorted(map(len, stars.values())) == [6] * 57
    expected = {(u, *sorted(pair)) for u, star in stars.items() for pair in itertools.combinations(star, 2)}
    assert len(expected) == 855
    supports, directions, table, encoded, seen = 0, 0, {}, {}, set()
    for record in cert['certificates']:
        u = record['node']
        i, j = record['edges']
        row = (u, *sorted([i, j]))
        assert row in expected and row not in seen
        seen.add(row)
        assert 'strictSide' not in record
        p = tuple(tuple(map(F, c)) for c in record['plane'])
        coefficients = primitive(p)
        pi = table.setdefault(coefficients, len(table))
        encoded[(u, i, j)] = pi
        for e, sense in ((i, 1), (j, -1)):
            d, vertices = endpoints[u, e]
            assert sense * sgn(dot(d, p[:3])) >= 0
            directions += 1
            for x, cap in vertices:
                assert sense * sgn(add(dot(x, p[:3]), p[3])) >= int(not cap)
                supports += 1
    assert expected == seen and cert['exactVerified'] == len(seen)
    packed = {'witnessSHA256': digest(wfile), 'sourceShapeSHA256': digest(geometry),
              'sourceSymmetrySHA256': digest(symmetry), 'certificateSHA256': digest(certfile),
              'phiPower': k, 'planeCoefficientOrder': ['nx_a', 'nx_b', 'ny_a', 'ny_b', 'nz_a',
              'nz_b', 'c_a', 'c_b'], 'planes': list(table),
              'rows': [[u, i, j, ref] for (u, i, j), ref in sorted(encoded.items())],
              'supportSigns': supports, 'recessionSigns': directions}
    packet.write_text(json.dumps(packed, separators=(',', ':')) + '\n')
    print(len(seen), 'incident pairs;', supports, 'exact mesh signs;', directions, 'recession signs;',
          len(table), 'unique integer planes; bytes', packet.stat().st_size)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('witness', type=Path)
    parser.add_argument('cert', type=Path)
    parser.add_argument('packet', type=Path)
    args = parser.parse_args()
    replay(args.witness, args.cert, args.packet)
