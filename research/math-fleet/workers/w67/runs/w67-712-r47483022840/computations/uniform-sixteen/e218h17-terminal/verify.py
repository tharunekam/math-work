"""Verify all arithmetic certificates and optionally replay the native marked census."""
import argparse
import gzip
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading

ROOT = Path(__file__).resolve().parent

def arithmetic():
    first = json.loads((ROOT / 'first-pass.json').read_text())
    initial = json.loads((ROOT / 'base.json').read_text())['12']
    caps = {}
    for marks in (2, 3, 4):
        cap = initial[:]
        for _ in range(4):
            for record in first:
                if record['marks'] > marks:
                    continue
                for holes in range(record['holes'] + 1):
                    if cap[holes] == record['ordinary']:
                        cap[holes] -= 1
        caps[str(marks)] = cap
    assert caps == json.loads((ROOT / 'marked-caps.json').read_text())
    profiles = []
    for degrees, old_caps in json.loads((ROOT / 'tight124.json').read_text()):
        isolates = degrees.count(0)
        new_caps = []
        for index, degree in enumerate(degrees):
            values = [-10000] * (2 * degree + 1)
            values[0] = 0
            for other, other_degree in enumerate(degrees):
                if other == index:
                    continue
                marks = min(4, isolates - int(degree == 0) - int(other_degree == 0))
                following = [-10000] * len(values)
                for common in range(max(0, degree + other_degree - 17), min(degree, other_degree) + 1):
                    cap = caps[str(marks)][17 - degree - other_degree + common]
                    for total in range(common, len(values)):
                        following[total] = max(following[total], values[total - common] + cap)
                values = following
            new_caps.append(min(old_caps[index], values[-1] // 10))
        if sum(new_caps) >= 2398:
            profiles.append([degrees, new_caps])
    assert profiles == json.loads((ROOT / 'pairmarked14.json').read_text())
    spec = importlib.util.spec_from_file_location('marked_pair', ROOT / 'marked_pair.py')
    model = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(model)
    receipts = [json.loads(line) for line in (ROOT / 'marked-pair-cert-0-of-1.jsonl').read_text().splitlines()]
    assert [record['i'] for record in receipts] == list(range(12))
    excluded = []
    for receipt in receipts:
        if receipt['status'] != 'excluded':
            continue
        inequalities, equalities, maxima = model.build(profiles[receipt['i']], True)
        rows = inequalities + equalities + [({index: -value for index, value in row.items()}, -bound)
                                           for row, bound in equalities]
        coefficients = [0] * len(maxima)
        right = 0
        for index, weight in receipt['lambda']:
            assert isinstance(weight, int) and weight > 0
            row, bound = rows[index]
            right += weight * int(bound)
            for column, value in row.items():
                coefficients[column] += weight * int(value)
        lower = sum(min(value, 0) * int(maximum) for value, maximum in zip(coefficients, maxima))
        assert lower > right and lower - right == receipt['gap']
        excluded.append(receipt['i'])
    assert excluded == list(range(8))
    remaining = profiles[8:]
    assert all(degrees.count(0) == 4 and min(degrees[4:]) >= 4 and sum(bounds) == 2398
               for degrees, bounds in remaining)
    words = (ROOT / 'ordinary75.txt').read_text().splitlines()
    assert len(words) == 20
    triples = list(itertools.combinations(range(10), 3))
    support_types = []
    for index, word in enumerate(words):
        assert len(word) == 120 and word.count('1') == 75
        degree = [sum(word[position] == '1' and vertex in triple
                      for position, triple in enumerate(triples)) for vertex in range(10)]
        if max(degree) <= 23:
            support_types.append({'index': index, 'degrees': degree})
    assert len(support_types) == 10
    return {'initial_profiles': 32, 'marked_profiles': 12, 'excluded': excluded,
            'remaining_profiles': remaining, 'ordinary_support_types': support_types}

def replay():
    first = json.loads((ROOT / 'first-pass.json').read_text())
    records = []
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        commands = [
            ['cc', '-pipe', '-O3', '-mpopcnt', ROOT / 'joint-filter.c', '-o', directory / 'filter'],
            ['c++', '-pipe', '-std=c++20', '-O3', '-mpopcnt', ROOT / 'marked.cpp', '-o', directory / 'marked'],
        ]
        for command in commands:
            subprocess.run(list(map(str, command)), check=True, capture_output=True)
        for expected in first:
            ordinary, holes, marks = (expected[key] for key in ('ordinary', 'holes', 'marks'))
            output_path = directory / 'marked-output'
            error_path = directory / 'marked-error'
            parent_count = [0]
            errors = []
            with output_path.open('wb') as output, error_path.open('wb') as error:
                marked = subprocess.Popen([str(directory / 'marked'), str(holes), '36', str(12 - marks)],
                                          stdin=subprocess.PIPE, stdout=output, stderr=error)
                selected = subprocess.Popen([str(directory / 'filter'), '12', '36', str(holes)],
                                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                def feed():
                    try:
                        with gzip.open(ROOT / 'ordinary12.gz', 'rb') as parents:
                            for word in parents:
                                if word.count(b'1') == ordinary:
                                    selected.stdin.write(word)
                                    parent_count[0] += 1
                        selected.stdin.close()
                    except BaseException as failure:
                        errors.append(repr(failure))
                producer = threading.Thread(target=feed)
                producer.start()
                qualified = 0
                digest = hashlib.sha256()
                while True:
                    block = selected.stdout.read(1 << 16)
                    if not block:
                        break
                    marked.stdin.write(block)
                    qualified += block.count(b'\n')
                    digest.update(block)
                marked.stdin.close()
                producer.join()
                selected_error = selected.stderr.read().decode()
                assert not errors and selected.wait() == 0 and marked.wait() == 0
            text = error_path.read_text().strip()
            fields = dict(item.split('=') for item in text.split())
            assert parent_count[0] == expected['processed'] and qualified == expected['joint']
            assert int(fields['input']) == qualified and int(fields['feasible']) == 0
            assert int(fields['nodes']) == expected['nodes'] and output_path.stat().st_size == 0
            records.append({'ordinary': ordinary, 'holes': holes, 'marks': marks,
                            'parents': parent_count[0], 'qualified': qualified,
                            'qualified_sha256': digest.hexdigest(),
                            'filter': selected_error.strip(), 'marked': text, 'exit': 0})
    return records

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    arguments = parser.parse_args()
    predecessor = json.loads(subprocess.run(
        ['node', str(ROOT / 'predecessor.cjs')], capture_output=True, text=True, check=True).stdout)
    assert predecessor['tight'] == json.loads((ROOT / 'tight124.json').read_text())
    assert predecessor['base'] == json.loads((ROOT / 'base.json').read_text())
    assert len(predecessor['profiles']) == 338
    result = arithmetic()
    from verify_pairs import replay as replay_pairs
    result['terminal_attachments'] = replay_pairs('pair-certificates.json')
    result['conclusion'] = {'order': 14, 'ordinary': 218, 'holes_at_most': 17,
                            'blank_pairs_at_most': 30, 'exists': False}
    result['input_sha256'] = hashlib.sha256((ROOT / 'ordinary12.gz').read_bytes()).hexdigest()
    if arguments.replay:
        result['native_replay'] = replay()
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
