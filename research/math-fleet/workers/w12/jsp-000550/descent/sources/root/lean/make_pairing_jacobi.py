#!/usr/bin/env python3
"""Emit small, named Lean reciprocity steps from the exact cyclic HNF certificate.

The generator is untrusted: every modular reduction and sign step is checked
by Lean, using Mathlib's standard lemmas for the mathematical Jacobi symbol.
No factoring of the 120-digit ideal norm is required.
"""
from pathlib import Path
import json

here=Path(__file__).resolve().parent
data=json.loads((here.parents[1]/'general/ratio2/matching-pairing/fisher-local/cyclic_good.json').read_text())
n=data['norm'];r=data['residue'];assert n>0 and n%2 and 0<r<n
steps=[];a,b=r,n
while a!=1:
 assert a>0 and b%2
 if a%4==0: rule='double_even';aa,bb=a//4,b;sgn=1
 elif a%2==0:
  rule='even_odd'+{1:'₁',3:'₃',5:'₅',7:'₇'}[b%8];aa,bb=a//2,b;sgn=-1 if b%8 in (3,5) else 1
 else:
  rule='qr₁_mod' if a%4==1 else ("qr₁'_mod" if b%4==1 else 'qr₃_mod')
  aa,bb=b%a,a;sgn=-1 if rule=='qr₃_mod' else 1
 steps.append((a,b,rule,aa,bb,sgn));a,b=aa,bb

rows=['import Mathlib.Tactic.NormNum.LegendreSymbol','',
 '/-! The integer Jacobi calculation in the good-prime part of the JSP-000550',
 'coefficient-two pairing. Every step is a named quadratic-reciprocity or',
 'two-adic reduction lemma with kernel-checked numeral equalities. The',
 'number-field reduction to this symbol and the original conjecture are not',
 'formalized in this file. Regenerate with make_pairing_jacobi.py. -/',
 '', 'namespace JSP000550.CoefficientTwo', 'open Mathlib.Meta.NormNum','',
 f'def goodIdealNorm : Nat := {n}',f'def goodCyclicResidue : Int := {r}','',
 f'private theorem step{len(steps)} : jacobiSymNat 1 {b} = 1 := jacobiSymNat.one_left _','']
v=1
for i in reversed(range(len(steps))):
 a,b,rule,aa,bb,s=steps[i];w=s*v
 arg=aa
 rows += [f'private theorem step{i} : jacobiSymNat {a} {b} = ({w} : Int) :=',
  f'  jacobiSymNat.{rule} {a} {b} {arg} ({v} : Int) rfl rfl rfl step{i+1}','']
 v=w
assert v==-1==data['jacobi']
rows+=['theorem goodIdealNorm_odd : goodIdealNorm % 2 = 1 := rfl','',
 'theorem goodCyclicResidue_jacobi : jacobiSym goodCyclicResidue goodIdealNorm = -1 := step0','',
 'end JSP000550.CoefficientTwo','',
 '#print axioms JSP000550.CoefficientTwo.goodIdealNorm_odd',
 '#print axioms JSP000550.CoefficientTwo.goodCyclicResidue_jacobi','']
(here/'ExactPairingJacobi.lean').write_text('\n'.join(rows))
print(json.dumps({'steps':len(steps),'norm_digits':len(str(n)),'residue_digits':len(str(r)),'derived_sign':v}))
