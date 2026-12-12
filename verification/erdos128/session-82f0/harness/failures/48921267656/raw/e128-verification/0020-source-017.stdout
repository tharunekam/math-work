"""Generate ordinary explicit full-threshold donor leaf modules.

Session sess-20261211-2255-82f0. The input is one of the two immutable
full-domain rational packets already accepted by both independent checkers.
All original weights, capacities, and signed branch rows round-trip exactly.
No existing Compact/Data or Leaf3 file is read as a proof or overwritten.
Generated sources remain uncompiled until strict and fresh-kernel gates pass.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import argparse
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
ROOT = OWNED.parents[2]
SCALE = 40
PACKETS = {
    'baseline': ('full-2-5-compressed.json', '41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'),
    'vertices': ('full-2-5-vertices.json', 'c8e077ab4a307349f6fe6da8dc02903334de969418cebc823b5cbe8bfd4df9c2'),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, separators=(',', ':')).encode()


def tab(items):
    return 'tab [' + ', '.join(map(str, items)) + ']'


def signed(value):
    return str(value) if value >= 0 else '(' + str(value) + ')'


def dual(entries, row_count):
    den = lcm(*(F(value).denominator for _, value in entries))
    mass = sum((F(value) for index, value in entries if index == 0), F(0)) * den
    assert den > 0 and mass.denominator == 1
    terms = [[index - 1, int(F(value) * den)] for index, value in entries if index and F(value)]
    assert all(0 <= index < row_count and value >= 0 for index, value in terms)
    return {'den': den, 'mass': int(mass), 'terms': terms}


def decoded_dual(value):
    result = [[0, str(F(value['mass'], value['den']))]] if value['mass'] else []
    result += [[index + 1, str(F(coefficient, value['den']))] for index, coefficient in value['terms']]
    return sorted(result)


def collect(node, path, output):
    if node[0] == 'b':
        _, normal, threshold, ge, le = node
        assert F(threshold) == F(1, 2) and all(x in (0, 1) for x in normal)
        mask = sum(int(value) << i for i, value in enumerate(normal))
        collect(ge, path + [(mask, 1)], output)
        collect(le, path + [(mask, -1)], output)
    else:
        assert node[0] == 'q'
        output.append((node, path))


def encode(node, path, graph):
    products, halves, squares = node[1]
    rows = [(tuple(-x for x in graph.bits(mask)), -16) for mask in graph.MAXIMAL]
    rows.append((tuple(int(v in graph.HEAVY) for v in graph.LABELS), 20))
    rows += [(tuple(sign * ((mask >> i) & 1) for i in range(13)), sign * 20)
             for mask, sign in path]
    weights = [F(value) for _, _, value in products]
    weights += [F(value) for _, _, value, _, _ in halves]
    weights += [F(value) for _, value in squares]
    den = lcm(*(value.denominator for value in weights))
    encoded_products = [[i, j, int(F(value) * den)] for i, j, value in products]
    encoded_squares = [[normal, int(F(value) * den)] for normal, value in squares]
    encoded_halves = [{'mask': mask, 'pivot': pivot, 'weight': int(F(value) * den),
                      'low': dual(lo, len(rows)), 'high': dual(hi, len(rows))}
                     for mask, pivot, value, lo, hi in halves]
    assert den > 0 and sum(value['weight'] for value in encoded_halves) == den
    assert all(value['weight'] > 0 and not (value['mask'] >> value['pivot']) & 1
               for value in encoded_halves)
    decoded = ['q', [
        [[i, j, str(F(value, den))] for i, j, value in encoded_products],
        [[value['mask'], value['pivot'], str(F(value['weight'], den)),
          decoded_dual(value['low']), decoded_dual(value['high'])] for value in encoded_halves],
        [[normal, str(F(value, den))] for normal, value in encoded_squares],
    ]]
    assert decoded == node
    normals = [[40 * int(i == j) for j in range(13)] for i in range(13)]
    normals += [[40 * value - beta for value in normal] for normal, beta in rows]
    residual = [[3200 * den for _ in range(13)] for _ in range(13)]

    def subtract(multiplier, a, b):
        for i in range(13):
            for j in range(13):
                residual[i][j] -= multiplier * (a[i] * b[j] + a[j] * b[i])

    for i, j, weight in encoded_products:
        assert 0 <= i <= j < len(normals) and weight >= 0
        subtract(25 * weight, normals[i], normals[j])
    for normal, weight in encoded_squares:
        assert len(normal) == 13 and weight >= 0
        subtract(40000 * weight, normal, normal)
    adjacency = [[0] * 13 for _ in range(13)]
    for i, j in graph.EDGES:
        adjacency[i][j] = adjacency[j][i] = 1
    for value in encoded_halves:
        selected = graph.bits(value['mask'])
        pivot = value['pivot']
        neighbors = [selected[i] * adjacency[pivot][i] for i in range(13)]
        for i in range(13):
            for j in range(13):
                energy2 = (2 * adjacency[i][j] * selected[i] * selected[j]
                           - 2 * selected[i] * neighbors[j] - 2 * neighbors[i] * selected[j]
                           + neighbors[i] + neighbors[j])
                residual[i][j] -= 40000 * value['weight'] * energy2
        for part, target, threshold in [
            ('low', tuple(-x for x in selected), -20),
            ('high', tuple(selected[i] + int(i == pivot) for i in range(13)), 20),
        ]:
            witness = value[part]
            actual = [witness['mass'] + sum(coefficient * rows[index][0][i]
                                            for index, coefficient in witness['terms']) for i in range(13)]
            actual_bound = 40 * witness['mass'] + sum(coefficient * rows[index][1]
                                                     for index, coefficient in witness['terms'])
            assert all(witness['den'] * wanted - got >= 0 for wanted, got in zip(target, actual))
            assert actual_bound - witness['den'] * threshold >= 0
    assert all(value >= 0 for row in residual for value in row)
    return {'den': den, 'rows': rows, 'products': encoded_products,
            'squares': encoded_squares, 'halves': encoded_halves, 'residual': residual}


def emit(mode, index, node, path, data):
    mode_name = mode.title()
    namespace = f'E128Session82f0.FullExplicit.{mode_name}.Cell{index:04d}'
    count = len(data['rows'])
    system = 'd1BaseSystem'
    for mask, sign in path:
        normal = f'(maskNormal {mask})' if sign == 1 else f'(fun i => -maskNormal {mask} i)'
        system = f'({system}.append {normal} {signed(20 * sign)})'
    lines = ['import E128Session82f0.FullExplicit.Support', '',
             '/- Session sess-20261211-2255-82f0. Exact explicit data from the',
             f'full2/5 {mode} packet, leaf{index}; every actual signed path row is retained.',
             'Original donor/certificate credit: W9061604/W160/W17/@AmfixXx/@sanchan.',
             'The closed integer check still requires strict compilation and kernel replay. -/', '',
             'set_option autoImplicit false', '', f'namespace {namespace}', '',
             'open E128Session82f0.Compact E128Session82f0.FullExplicit', '',
             f'def system : LinearSystem {count} := {system}', '',
             f'def literalSystem : LinearSystem {count} :=',
             '  { row := ' + tab(tab(map(signed, normal)) for normal, _ in data['rows']),
             '    beta := ' + tab(signed(beta) for _, beta in data['rows']) + ' }', '',
             'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 1000000 in',
             'private theorem rows_match : ∀ i j, literalSystem.row i j = system.row i j := by',
             '  decide +kernel', '',
             'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 1000000 in',
             'private theorem betas_match : ∀ i, literalSystem.beta i = system.beta i := by',
             '  decide +kernel', '',
             'theorem system_match : literalSystem = system :=',
             '  system_ext literalSystem system rows_match betas_match', '']
    for number, value in enumerate(data['halves']):
        for part in ('low', 'high'):
            witness = value[part]
            lines += [f'def {part}{number} : Dual {count} :=',
                      f"  {{ den := {witness['den']}",
                      f"    massCoeff := {signed(witness['mass'])}",
                      f"    terms := {len(witness['terms'])}",
                      '    row := ' + tab(i for i, _ in witness['terms']),
                      '    coeff := ' + tab(value for _, value in witness['terms']) + ' }', '']
    lines += [f'def data : Leaf {count} :=', f"  {{ den := {data['den']}",
              f"    productCount := {len(data['products'])}",
              '    products := ' + tab(f'⟨{i}, {j}, {weight}⟩' for i, j, weight in data['products']),
              f"    squareCount := {len(data['squares'])}",
              '    squares := ' + tab('⟨' + tab(map(signed, normal)) + f', {weight}⟩'
                                      for normal, weight in data['squares']),
              f"    halfCount := {len(data['halves'])}",
              '    halves := ' + tab(f"⟨⟨{value['mask']}, {value['pivot']}⟩, {value['weight']}, low{number}, high{number}⟩"
                                     for number, value in enumerate(data['halves'])) + ' }', '',
              'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 1000000 in',
              'theorem literal_checked : CheckLeaf literalSystem d1Graph data := by',
              '  decide +kernel', '',
              'theorem checked : CheckLeaf system d1Graph data := by',
              '  simpa only [system_match] using literal_checked', '',
              'theorem sound (w : W) (hw : ∀ i, 0 ≤ w i) (hs : system.Holds w) : Good d1Graph w :=',
              '  leaf_sound system d1Graph data checked w hw hs', '',
              f'end {namespace}', '']
    output = ROOT / f'lemmas/E128Session82f0/FullExplicit/{mode_name}/Cell{index:04d}.lean'
    output.parent.mkdir(parents=True, exist_ok=True)
    raw = '\n'.join(lines).encode()
    output.write_bytes(raw)
    return {'path': str(output.relative_to(ROOT)), 'module': namespace, 'bytes': len(raw),
            'sha256': sha(raw), 'leaf_index': index, 'leaf_sha256': sha(canonical(node)),
            'signed_path': [[mask, sign] for mask, sign in path],
            'signed_path_sha256': sha(canonical(path)), 'rows': count,
            'products': len(data['products']), 'squares': len(data['squares']),
            'halves': len(data['halves']), 'common_denominator': str(data['den']),
            'minimum_integer_residual': str(min(value for row in data['residual'] for value in row)),
            'residual_sha256': sha(canonical(data['residual'])),
            'exact_record_roundtrip': True, 'all_capacity_duals_checked': True,
            'all169_integer_residual_entries_checked': True,
            'theorems': [namespace + '.checked', namespace + '.sound']}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--packet', choices=PACKETS, required=True)
    parser.add_argument('--indices', default='28', help='Comma-separated zero-based indices, or all.')
    args = parser.parse_args()
    name, digest = PACKETS[args.packet]
    raw = (OWNED / 'search/full-2-5' / name).read_bytes()
    assert sha(raw) == digest
    packet = json.loads(raw)
    assert packet['alpha'] == '2/5' and packet['orientation'] == []
    reviewer = HERE / 'rational-squares/independent_square_review.py'
    assert sha(reviewer.read_bytes()) == '9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af'
    spec = importlib.util.spec_from_file_location('explicit_graph', reviewer)
    graph = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(graph)
    records = []
    collect(packet['tree'], [], records)
    assert len(records) == 1694
    indices = list(range(len(records))) if args.indices == 'all' else [int(v) for v in args.indices.split(',')]
    files = []
    for index in indices:
        assert 0 <= index < len(records)
        node, path = records[index]
        data = encode(node, path, graph)
        files.append(emit(args.packet, index, node, path, data))
        if len(files) % 100 == 0:
            print(json.dumps({'generated': len(files), 'mode': args.packet}), flush=True)
    result = {'session_id': 'sess-20261211-2255-82f0', 'kind': 'EXPLICIT_FULL_THRESHOLD_LEAF_SOURCE_GENERATION',
              'packet': args.packet, 'packet_sha256': digest, 'generator_sha256': sha(Path(__file__).read_bytes()),
              'graph_reviewer_sha256': sha(reviewer.read_bytes()), 'alpha': '2/5', 'orientation': [],
              'all_original_tree_leaves': len(records), 'generated_indices': indices,
              'scope': 'Each leaf retains exactly its own signed append path; full-domain assembly is separate.',
              'files': files, 'source_bytes': sum(value['bytes'] for value in files),
              'lean_acceptance': False, 'full_donor_proved': False, 'registered_stock_verdict': False}
    output = HERE / f'full-explicit-{args.packet}-manifest.json'
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'uncompiled_sources_generated', 'mode': args.packet,
                      'count': len(files), 'source_bytes': result['source_bytes'],
                      'manifest_sha256': sha(output.read_bytes())}), flush=True)


if __name__ == '__main__':
    main()
