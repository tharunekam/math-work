"""Certify the remaining square class independently of PARI."""
from math import prod
from pathlib import Path
from zipfile import ZipFile
import json


def main():
    base = Path(__file__).resolve().parent
    a, b, c = (1, 22861, 38406481)
    abc = [a, b, c]
    e = (-a*b, -a*c, -b*c)
    d = [1, 1905, 1905]
    q = 217132804
    numerator = 3511397093352506221049
    ordinate = 18564916498114661832682577984719983525
    roots = [67743758115, 30860353403, 4661523085669]
    offsets = [numerator - z*q*q for z in e]
    assert offsets == [v*t*t for v,t in zip(d, roots)]
    assert prod(offsets) == ordinate**2
    with ZipFile(base / 'rank-ledgers.zip') as z:
        classes = json.loads(z.read('selmer-cover-cases.json'))
        previous = json.loads(z.read('selmer-global-audit.json'))
    assert [abc, 1, d] in classes and [abc, 3, 4] in previous
    print('The missing Selmer class is represented. Rational rank = 4.')


if __name__ == '__main__':
    main()
