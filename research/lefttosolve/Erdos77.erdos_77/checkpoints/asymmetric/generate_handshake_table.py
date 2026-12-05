"""Generate Lean proofs using the odd-order even-degree witness where it improves a square bound."""
from pathlib import Path
from degree_table import table


def predecessor(k, l):
    if k == 1:
        return f'(Erdos77Certificate.classicalRamsey_one_le {l})'
    if k == 2:
        return f'(Erdos77Certificate.classicalRamsey_two_le {l})'
    return f'r{k}_{l}'


def generate(size=10):
    original, _ = table(size, True, False)
    bound, witness = table(size, True, True)
    order = sorted(((k, l) for k in range(3, size + 1) for l in range(3, size + 1)),
                   key=lambda pair: (sum(pair), pair))
    output = ['import RamseyTableBounds', 'import RamseyHandshakeCertificate', '',
              '/-! Ramsey upper bounds using the parity of degrees in an odd-order graph. -/', '',
              'namespace Erdos77HandshakeBounds', '', 'open Erdos77Table Erdos77Handshake', '']
    methods = {}
    for k, l in order:
        n = bound[k, l]
        w = witness[k, l]
        p, q = w['first_level']
        a, b = w['second_level']
        ds = range(max(0, n-q), min(n-1, p-1)+1)
        first = f'{predecessor(k-1,l)} {predecessor(l-1,k)}'
        second = f'{predecessor(k-2,l)} {predecessor(l-2,k)}'
        output.append(f'theorem r{k}_{l} : SimpleGraph.classicalRamsey {k} {l} ≤ {n} := by')
        if original[k,l] == n:
            method = 'prior bound'
            output.append(f'  exact Erdos77TableBounds.r{k}_{l}')
        elif not ds:
            method = 'degree caps'
            output += [f'  exact le_of_degree_caps {k} {l} {n} {p} {q} (by decide) (by decide) (by decide)',
                       f'    {first} (by decide)']
        elif n % 2 and all(d % 2 for d in ds):
            method = 'odd degrees'
            output += [f'  apply le_of_odd_degrees {k} {l} {n} {p} {q} (by decide) (by decide) (by decide)',
                       f'    {first}', '  rintro d e ⟨hd, he, hs⟩', '  omega']
        else:
            gap = lambda d: abs(3*(2*d-(n-1))-(a-b))
            t = min(map(gap, ds))
            base = 3*(n-1)*(n-1-2*(a+b)) + t*t
            proof = ['  · rintro d e ⟨hd, he, hs⟩', '    omega']
            if (a-b)**2 < base:
                method = 'square gap'
                output += [f'  apply le_of_square_gap {k} {l} {n} {p} {q} {a} {b} {t}']
                output += ['    (by decide) (by decide) (by decide) (by decide) (by decide)', f'    {first} {second}']
                output += proof + ['  · decide']
            else:
                method = 'even excess'
                assert n % 2
                u = min(gap(d) for d in ds if d % 2 == 0)
                assert n*t*t + u*u - t*t == w['residual_lower']
                assert n*(a-b)**2 < n*base + u*u-t*t
                output += [f'  apply le_of_even_gap {k} {l} {n} {p} {q} {a} {b} {t} {u}',
                           '    (by decide) (by decide) (by decide) (by decide) (by decide)', f'    {first} {second}']
                output += [proof[0], '    unfold signedGap', '    omega',
                           '  · rintro d e ⟨hd, he, hs⟩ hEven', '    unfold signedGap', '    omega', '  · decide']
        methods[method] = methods.get(method, 0) + 1
        output.append('')
    output += ['end Erdos77HandshakeBounds', ''] + [f'#print axioms Erdos77HandshakeBounds.r{k}_{l}' for k,l in order]
    return '\n'.join(output)+'\n', methods


if __name__ == '__main__':
    source, methods = generate()
    Path(__file__).with_name('RamseyHandshakeBounds.lean').write_text(source)
    print(methods)
