from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import base64
import gzip
import hashlib
import json
from math import gcd


def profiles(n, matrices):
    translation = Counter()
    rotation = Counter()
    for a,b,c,d in matrices:
        assert (a*d-b*c) % n == 1
        trace = (a+d) % n
        translation[trace,c] += 1
        rotation[trace,(b-c) % n] += 1
    return translation, rotation


def trace_certificate(n, translation, rotation):
    """Inputs contain only the two projected multiplicity vectors."""
    size = sum(translation.values())
    assert sum(rotation.values()) == size
    move_t = defaultdict(int)
    move_s = defaultdict(int)
    triangular_modulus = n
    diagonal_modulus = n
    for (t,c), amount in translation.items():
        period = n // gcd(gcd(n,c),t*t-4)
        bound = amount + (amount % period != 0)
        for target in ((t+c) % n, (t-c) % n):
            move_t[target,c] = max(move_t[target,c],bound)
        triangular_modulus = gcd(triangular_modulus,c)
        diagonal_modulus = gcd(diagonal_modulus,c)
    for (t,y), amount in rotation.items():
        # Commutation implies t^2+y^2=4. Over odd moduli this is equivalent.
        no_fixed_point = (t*t+y*y-4) % n != 0
        bound = amount + (no_fixed_point and amount % 2 != 0)
        for target in ((y,-t % n), (-y % n,t)):
            move_s[target] = max(move_s[target],bound)
        diagonal_modulus = gcd(diagonal_modulus,y)
    trace_t = Counter()
    trace_s = Counter()
    for (t,c), bound in move_t.items():
        trace_t[t] += max(0,bound-translation[t,c])
    for (t,y), bound in move_s.items():
        trace_s[t] += max(0,bound-rotation[t,y])

    for (t,c), amount in translation.items():
        if c != 0:
            continue
        multiplicity = 1 if (t*t-4) % n == 0 else 2
        assert amount % multiplicity == 0
        remainder = (amount // multiplicity) % n
        extra = multiplicity * min(2,n-remainder) if remainder else 0
        previous = max(0,move_t[t,c]-amount)
        trace_t[t] += max(0,extra-previous)

    trace_bound = sum(max(trace_t[t],trace_s[t]) for t in trace_t.keys() | trace_s.keys())
    lower = trace_bound
    if triangular_modulus > 1:
        lower = max(lower,size)
    if diagonal_modulus > 1:
        lower = max(lower,(2 if diagonal_modulus == 2 else 3)*size)
    return dict(n=n,size=size,trace=trace_bound,certified=lower,
                triangular_modulus=triangular_modulus,diagonal_modulus=diagonal_modulus)


def actual_exterior(n, matrices):
    original = set(map(tuple,matrices))
    assert len(original) == len(matrices)
    boundary = set()
    for a,b,c,d in original:
        for z in [(a,b+a,c,d+c),(a,b-a,c,d-c),(b,-a,d,-c),(-b,a,-d,c),
                  (a+c,b+d,c,d),(a-c,b-d,c,d),(-c,-d,a,b),(c,d,-a,-b)]:
            boundary.add(tuple(x % n for x in z))
    return len(boundary-original)


OLD_FILES = [
    'odd-terminal-above-24-549-633', 'odd-terminal-above-24-659-729',
    'odd-terminal-above-24-733-823', 'odd-terminal-above-24-833-867',
    'odd-terminal-above-24-871-973', 'odd-terminal-above-24-981-993',
    'projective-compact-343-529-challenge', 'projective-compact-531-1021-challenge-a',
    'projective-compact-531-1021-challenge-b', 'terminal-bulk-203-337-challenge',
    'terminal-bulk-3-199']
NEW_PACKETS = ['1025-1051','1052-1078','1079-1105','1106-1129',
               '1130-1153','1154-1177','1178-1200']


def inputs(root):
    old = {}
    for name in OLD_FILES:
        for line in (root / (name+'.jsonl')).read_text().splitlines():
            record = json.loads(line)
            n = record['n']
            if n >= 5 and n % 2:
                assert len(record['matrices']) == record['terminal']
                matrices = sorted(map(tuple,record['matrices']))
                if n in old:
                    assert old[n] == matrices
                old[n] = matrices
    assert len(old) == 187
    for n, matrices in sorted(old.items()):
        yield n, matrices, None
    new_levels = []
    for name in NEW_PACKETS:
        outer = json.loads((root/'row-fiber'/('signed-row-fibers-'+name+'.json')).read_text())
        raw = gzip.decompress(base64.b64decode(outer['gzip_base64'],validate=True))
        assert hashlib.sha256(raw).hexdigest() == outer['sha256']
        records = [json.loads(line) for line in raw.splitlines()]
        assert [row['n'] for row in records] == outer['levels']
        for row in records:
            assert len(row['terminal']) == row['signed'][-1]
            new_levels.append(row['n'])
            yield row['n'], row['terminal'], row['signed'][-2]
    assert new_levels == list(range(1025,1201))


def summarize(rows):
    ratio = min(Fraction(r['certified'],r['size']) for r in rows)
    return dict(levels=len(rows),all_descend=sum(r['certified']>=r['size'] for r in rows),
                at_least_double=sum(r['certified']>=2*r['size'] for r in rows),
                at_least_triple=sum(r['certified']>=3*r['size'] for r in rows),
                minimum=str(ratio),minimizers=[r['n'] for r in rows
                                               if Fraction(r['certified'],r['size'])==ratio])


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--input-root',type=Path,default=Path(__file__).resolve().parents[1]/'enumeration')
    parser.add_argument('--compact',type=Path,help='optional decoded [n, matrices, predecessor] records')
    args=parser.parse_args()
    source = json.loads(args.compact.read_text()) if args.compact else inputs(args.input_root)
    old, fresh = [], []
    for n,matrices,predecessor in source:
        row = trace_certificate(n,*profiles(n,matrices))
        exterior = actual_exterior(n, matrices)
        assert row['certified'] <= exterior
        row['actual_exterior']=exterior
        if n >= 1025:
            assert exterior <= predecessor
            row['actual_predecessor']=predecessor
        (fresh if n>=1025 else old).append(row)
    assert len(old)==187 and [r['n'] for r in fresh]==list(range(1025,1201))
    table = json.loads(Path(__file__).with_name('terminal-trace-levels.json').read_text())
    def row_values(r):
        return [r['n'],r['size'],r['trace'],r['certified'],r['actual_exterior'],r.get('actual_predecessor')]
    assert table['archived_odd'] == list(map(row_values,old))
    assert table['new_contiguous'] == list(map(row_values,fresh))
    result=dict(archived=summarize(old), independent=summarize(fresh),
                independent_odd=summarize([r for r in fresh if r['n']%2]),
                independent_even=summarize([r for r in fresh if not r['n']%2]),
                heavy=[r for r in fresh if r['n'] in (1115,1135,1151)])
    expected=Path(__file__).with_name('terminal-trace-results.json')
    if expected.exists():
        assert result==json.loads(expected.read_text())
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
