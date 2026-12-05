"""Bind to accepted H1/H2 sources and test coefficient extraction by word expansion."""
import argparse
import hashlib
from itertools import product
from pathlib import Path


def value(digits):
    n = 0
    for a in reversed(digits):
        n = 10*n+a
    return n


def diff_value(digits):
    return value([abs(x-y) for x, y in zip(digits, digits[1:])])


def bind(path, digest, fragments):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    for fragment in fragments:
        assert fragment.encode() in raw


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('reduction', type=Path)
    parser.add_argument('accepted_h1', type=Path)
    args = parser.parse_args()
    bind(args.reduction, 'bcc69fad1b6ec1cf7ce35b00098c6cc48e1f6e9f8035032e196a4a8409a8d6e0',
         ['def H2 : Prop :=', '0 < di ∧ 0 < dj', '∀ k : Fin 3,'])
    bind(args.accepted_h1, 'd9eb4e771478516b164127a40da09aea1e593a9abcb09ce32db455f4a11fd3d4',
         ['refine ⟨p*d*r*(V+d*H),', 'readEdges g b (b :: v)', 'readEdges g top (b :: hi)',
          'reading_quadratic lo u mid v hi a b t hw edgeDifference'])
    rows = const = 0
    for w in (1,2,3):
        for b, a, top in product(range(10), range(10), (1,9)):
            for v in {(b,)*w, (b,)+(0,)*(w-1), (b,)+(9,)*(w-1)}:
                for tail in [(), (0,), (4,2)]:
                    for mid in [(), (9,), (3,0)]:
                        U = (a,)+(7,)*(w-1); M = (a,)+mid; H = (b,top)
                        q = 10**w; d = q-1; R = 10**(len(tail)+len(M)); rows += 1
                        words = [tail + U*k + M + v*k + H for k in range(3)]
                        for f, V, h in [(value,value(v),value(H)),
                                         (diff_value,diff_value(v+(b,)),diff_value(H))]:
                            y0,y1,y2 = map(f, words)
                            # s runs through 0,1,1+q; finite difference cancels B,C.
                            assert y2-(q+1)*y1+q*y0 == q*(q+1)*R*d*(V+d*h)
                        if all(c==b for c in v):
                            const += 1
                            assert 9*value(v)==b*d and diff_value(v+(b,))==0
    print(f'Two canonical source hashes verified. Both readers passed {rows} word families, including {const} constant upper blocks.')

if __name__ == '__main__':
    main()
