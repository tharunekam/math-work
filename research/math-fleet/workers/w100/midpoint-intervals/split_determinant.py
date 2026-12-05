"""Bisect the ninth interval's determinant certificate before reducing it in Lean."""
import argparse
import ast
from fractions import Fraction
import math
from pathlib import Path
import re


def halves(p):
    degree=len(p)-1
    left=[c/Fraction(2**i) for i,c in enumerate(p)]
    right=[sum(Fraction(math.comb(j,i),2**j)*p[j] for j in range(i,degree+1)) for i in range(degree+1)]
    return left,right


def literal(values):
    def term(q):
        if q.denominator==1:return str(q.numerator)
        return f'mkRat ({q.numerator}) {q.denominator}'
    return '['+', '.join(term(q) for q in values)+']'


def block(base, original, scope, name):
    base=base.replace('{CERT}',original)
    root='detRoot'
    lines=[base, 'private theorem checkChildren {n : Nat} {p : List Rat}',
           '    (l : check n (affine 0 (1/2) p) = true)',
           '    (r : check n (affine (1/2) (1/2) p) = true) : check (n+1) p = true := by',
           '  simp [check, l, r]', f'private def {root} : List Rat := {original}.detSign.core']
    nodes={root:scope}
    for parent in [root,root+'L',root+'R']:
        for suffix, a, values in zip(['L','R'], ['0','(1/2)'], halves(nodes[parent])):
            child=parent+suffix
            nodes[child]=values
            lines+= [f'private def {child} : List Rat := {literal(values)}',
                     f'private theorem link{child} : affine {a} (1/2) {parent} = {child} := by decide +kernel']
    for child in [root+t for t in ['LL','LR','RL','RR']]:
        lines.append(f'private theorem valid{child} : check 8 {child} = true := by decide +kernel')
    for child, depth in [(root+'L',9),(root+'R',9),(root,10)]:
        lines += [f'private theorem valid{child} : check {depth} {child} = true := by',
                  '  apply checkChildren', f'  · rw [link{child}L]; exact valid{child}L',
                  f'  · rw [link{child}R]; exact valid{child}R']
    lines += [f'theorem {name} : check {original}.detSign.depth {original}.detSign.core = true := valid{root}',
              f'#print axioms {name}']
    return '\n'.join(lines)+'\n'


def generate(directory, output):
    text=(directory/'SignCase9.lean').read_text()
    case=text[text.index('def case9 : MixedCertificate') : text.index('theorem sign_check0')]
    witness=re.compile(r'⟨([^,\n]+), (false|true), (false|true),\s*(\[[^\]]+\]),\s*(\[[^\]]+\]), (\d+)⟩')
    matches=list(witness.finditer(case))
    if len(matches)!=3 or matches[-1][6]!='10':raise ValueError('Unexpected determinant source')
    poly=[Fraction(n) for n in ast.literal_eval(matches[-1][5])]
    prelude=text[:text.index('theorem sign_check0')]
    (output/'Sign9Split.lean').write_text(block(prelude,'case9',poly,'ninth_determinant')+'end SpectralAudit\n')
    shared='import W100Data9\nnamespace SpectralAudit.Case9\nopen SpectralAudit.IntervalPolynomial\nnoncomputable section\nset_option maxRecDepth 120000\nset_option maxHeartbeats 100000000\n'
    (output/'W100Proof9_verified_9.lean').write_text(block(shared,'published',poly,'verified_9')+'end SpectralAudit.Case9\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('generated',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    generate(args.generated,args.output)
