import json
from pathlib import Path

folder = Path(__file__).resolve().parent
prefix = (folder / 'BareAffine.in').read_text()
rows = json.loads((folder / 'affine-input.json').read_text())

def integer(value):
    return '(' + ('pos' if value >= 0 else 'neg') + ' ' + str(abs(value)) + ')'

def vector(values):
    return '(Coeff.mk ' + ' '.join(integer(n) for n in values + [0] * (5-len(values))) + ')'

for page, offset in enumerate(range(0, len(rows), 12)):
    source = prefix
    for record in rows[offset:offset+12]:
        left = [record['old'], *record['oldRatios']]
        right = [record['modulus'], *record['palette']]
        names = []
        for j, (p, q) in enumerate(zip(left, right)):
            name = 'r%d_%d_%d' % (record['id'], record['index'], j)
            names.append(name)
            k = record['a'] ** (len(record['modulus'])-1) if j == 0 else record['div']
            source += 'theorem %s : agrees %s %s %s\n    %s\n    %s := rfl\n' % (
                name, integer(record['a']), integer(record['b']), integer(k), vector(p), vector(q))
        source += ''.join('#print axioms ' + name + '\n' for name in names)
    (folder / ('Affine%02d.lean' % page)).write_text(source + '\nend Erdos132.BareAffine\n')
