"""Emit a dependency-ordered Lean proof of every square-residual bound, without trusting Python."""
from math import isqrt
from pathlib import Path
from degree_table import table

def predecessor(k,l):
    if k==1:return f'(Erdos77Certificate.classicalRamsey_one_le {l})'
    if k==2:return f'(Erdos77Certificate.classicalRamsey_two_le {l})'
    return f'r{k}_{l}'

def generate(size=10):
    bound,witness=table(size,True,False)
    lines=['import RamseyTableCertificate','',
        '/-! Ramsey upper bounds from separate ordered edge caps and the integer degree interval. -/',
        '', 'namespace Erdos77TableBounds','',
        'open Erdos77Table','']
    order=sorted(((k,l) for k in range(3,size+1) for l in range(3,size+1)),key=lambda pair:(sum(pair),pair))
    for k,l in order:
        d=witness[k,l]
        n=bound[k,l]
        p,q=bound[k-1,l],bound[l-1,k]
        a,b=bound[k-2,l],bound[l-2,k]
        assert [p,q]==d['first_level'] and [a,b]==d['second_level']
        lines.append(f'theorem r{k}_{l} : SimpleGraph.classicalRamsey {k} {l} ≤ {n} := by')
        if d['reason']=='degree_caps':
            assert p-1+q-1<n-1
            lines += [f'  exact le_of_degree_caps {k} {l} {n} {p} {q} (by decide) (by decide) (by decide)',
                f'    {predecessor(k-1,l)} {predecessor(l-1,k)} (by decide)']
        else:
            assert d['reason']=='square_residual'
            t=isqrt(d['residual_lower']//n)
            assert n*t*t==d['residual_lower']
            lo=max(0,n-q);hi=min(n-1,p-1)
            # This independent full scan verifies the claimed gap before generating the Lean proof.
            assert min(abs(3*(2*x-(n-1))-(a-b)) for x in range(lo,hi+1))==t
            assert (a-b)**2<3*(n-1)*(n-1-2*(a+b))+t*t
            lines += [f'  apply le_of_square_gap {k} {l} {n} {p} {q} {a} {b} {t}',
                '    (by decide) (by decide) (by decide) (by decide) (by decide)',
                f'    {predecessor(k-1,l)} {predecessor(l-1,k)} {predecessor(k-2,l)} {predecessor(l-2,k)}',
                '  · rintro d e ⟨hd,he,hs⟩','    omega','  · decide']
        lines.append('')
    lines += ['end Erdos77TableBounds','']+[f'#print axioms Erdos77TableBounds.r{k}_{l}' for k,l in order]
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    path=Path(__file__).with_name('RamseyTableBounds.lean')
    path.write_text(generate())
    print(path.stat().st_size)
