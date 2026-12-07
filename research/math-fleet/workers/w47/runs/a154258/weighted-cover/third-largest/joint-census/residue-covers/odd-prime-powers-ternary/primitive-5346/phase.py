"""Check stripes of a Fibonacci sumset modulo every prime factor of a composite integer."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

PERIOD = 5346
STEP = PERIOD // 6
MODULUS = 866610539520426936072402737010058164403015552086439614009641495678096562658900934712368228570949518577790308588002094945794578879129998235968387082273843573415231384566689675457217598992019573646848960909554020785999724157740154052867922844117989476100816703731226372233789
PHASES = (
    ((0, 2), (2, 0), (0, 4), (4, 0)),
    ((2, 2), (2, 4), (4, 2), (4, 4)),
)
ROWS, COLS = 8, 12


def phase_data():
    fib = [0, 1]
    for _ in range(PERIOD):
        fib.append((fib[-1] + fib[-2]) % MODULUS)
    assert fib[PERIOD:] == [0, 1]
    xs = [sorted(fib[a + 6*i] for i in range(STEP)) for a in range(6)]
    ys = [sorted(pow(fib[a + 6*i], 2, MODULUS) for i in range(STEP)) for a in range(6)]
    weights = [
        Counter(
            (xs.index(xs[(a+3*u) % 6]), ys.index(ys[(b+3*v) % 6]))
            for a, b in seeds for u in (0, 1) for v in (0, 1)
        ) for seeds in PHASES
    ]
    assert all(sum(w.values()) == 16 for w in weights)
    return xs, ys, weights


def certify(values, modulus, binary):
    frequencies = Counter(v % modulus for v in values)
    roots = sorted(frequencies)
    data = (str(len(roots)) + '\n' + '\n'.join(map(str, roots)) + '\n').encode()
    proc = subprocess.run([str(binary), str(modulus)], input=data,
                          stdout=subprocess.PIPE, check=True)
    divisor = int(proc.stdout)
    proof = {
        'modulus': str(modulus), 'distinct': len(roots), 'points': len(values),
        'root_input_sha256': hashlib.sha256(data).hexdigest(),
        'gcd': str(divisor),
    }
    if divisor == 1:
        proof['cap'] = max(frequencies.values())
    else:
        assert 1 < divisor < modulus and modulus % divisor == 0
        children = [certify(values, d, binary) for d in sorted({divisor, modulus // divisor})]
        proof.update(children=children, cap=max(s['cap'] for s in children))
    return proof


def compute(out, phase, binary):
    xs, ys, weights = phase_data()
    a, b = map(int, phase.split('-'))
    assert (a, b) in set(weights[0]) | set(weights[1])
    out.mkdir(parents=True, exist_ok=True)
    path = out / (phase + '.json')
    records = []
    for i in range(ROWS):
        for j in range(COLS):
            cells = [x+y for x in xs[a][i::ROWS] for y in ys[b][j::COLS]]
            proof = certify(cells, MODULUS, binary)
            records.append({'i': i, 'j': j, 'proof': proof})
        print('checked', phase, 'stripe', i, 'of', ROWS, flush=True)
    assert sum(r['proof']['points'] for r in records) == STEP**2
    result = {'period': PERIOD, 'step': STEP, 'modulus': str(MODULUS), 'phase': phase,
              'weights': [w[a, b] for w in weights],
              'cap': sum(r['proof']['cap'] for r in records), 'records': records}
    path.write_text(json.dumps(result, sort_keys=True, separators=(',', ':'))+'\n')
    print(phase, 'cap', result['cap'], 'sha256', hashlib.sha256(path.read_bytes()).hexdigest())


def combine(directory):
    _, _, weights = phase_data()
    phases = sorted(set(weights[0]) | set(weights[1]))
    caps = [0, 0]
    for a, b in phases:
        phase = f'{a}-{b}'
        data = json.loads((directory / (phase + '.json')).read_text())
        assert data['period'] == PERIOD and data['step'] == STEP and data['modulus'] == str(MODULUS)
        assert data['phase'] == phase and data['weights'] == [w[a,b] for w in weights]
        rows = data['records']
        assert [(r['i'], r['j']) for r in rows] == [(i,j) for i in range(ROWS) for j in range(COLS)]
        assert sum(r['proof']['points'] for r in rows) == STEP**2
        assert data['cap'] == sum(r['proof']['cap'] for r in rows)
        for parity in range(2):
            caps[parity] += weights[parity][a, b] * data['cap']
    print('four sheets, uniform caps for every characteristic dividing residual', caps,
          'denominator', 16*STEP**2)
    return caps


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--phase')
    p.add_argument('--binary', type=Path)
    p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    if args.phase:
        if args.binary is None:
            p.error('--binary required with --phase')
        compute(args.out, args.phase, args.binary.resolve())
    else:
        combine(args.out)
