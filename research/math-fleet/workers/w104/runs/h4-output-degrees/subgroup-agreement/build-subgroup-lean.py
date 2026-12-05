"""Emit reduced-degree polynomial arithmetic certificates from the four group rows."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent

def divmod2(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        i = a.bit_length() - b.bit_length()
        q ^= 1 << i
        a ^= b << i
    return q, a

def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result

def poly(v):
    def mon(i):
        return '1' if i == 0 else 'x' if i == 1 else f'x^{i}'
    xs = [mon(i) for i in range(v.bit_length()) if (v >> i) & 1]
    return '(' + '+'.join(xs) + ')' if xs else '(0)'

def generate(row):
    h = row['h']
    f = int(row['minpoly'], 0)
    m = f.bit_length()-1
    coll = row['pairs']
    exps = {e for pair in coll for e in pair}
    exps.add(h)
    dependencies = set()
    def expand(e):
        if e < m or e in dependencies:
            return
        dependencies.add(e)
        expand(e//2)
        expand(e-e//2)
    for e in exps:
        expand(e)
    rem = lambda e: divmod2(1<<e, f)[1]
    def factor(e):
        return f'x^{e}'
    def term(e):
        return '1' if e == 0 else 'x' if e == 1 else f'x^{e}'
    lines = ['prelude','import Init.Grind.Ring.Field','import Init.Grind.Ring.CommSolver',
             'import Init.Grind.Lemmas','','namespace A401119.SubgroupAgreement',
             'open Lean.Grind','variable {K : Type} [Field K] [IsCharP K 2]',
             '',f'def polynomial{h} (x : K) : K := {poly(f)}','']
    for e in sorted(dependencies):
        a, b = e//2, e-e//2
        q, r = divmod2(mul(rem(a),rem(b)), f)
        lines += [f'private theorem reduced{h}_{e} (x : K) (hx : polynomial{h} x = 0) :',
                  f'    x^{e} = {poly(r)} := by',
                  f'  have eqn : {poly(rem(a))} * {poly(rem(b))} = {poly(r)} + polynomial{h} x * {poly(q)} := by',
                  f'    unfold polynomial{h}', '    grind only',
                  '  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn',
                  '  calc',
                  f'    x^{e} = {factor(a)} * {factor(b)} := Semiring.pow_add x {a} {b}']
        if a >= m or b >= m:
            repl = ', '.join(f'reduced{h}_{k} x hx' for k in dict.fromkeys([a,b]) if k>=m)
            lines += [f'    _ = {poly(rem(a))} * {poly(rem(b))} := by rw [{repl}]']
        lines += [f'    _ = {poly(r)} := eqn', '']
    base = '+'.join(term(e) for e in coll[0])
    goals = [f'x^{h} = 1']+[base+' = '+'+'.join(term(e) for e in pair) for pair in coll[1:]]
    lines += [f'/-- Equal sums of the displayed power pairs hold over every characteristic-two field. -/',
              f'theorem order{h}_relations (x : K) (hx : polynomial{h} x = 0) :',
              '    '+' ∧ '.join(goals)+' := by', '  refine ⟨'+', '.join('?_' for g in goals)+'⟩',
              f'  · exact reduced{h}_{h} x hx']
    for pair in coll[1:]:
        ks = [k for k in dict.fromkeys(coll[0]+pair) if k >= m]
        lines += ['  · '+ ('rw ['+', '.join(f'reduced{h}_{k} x hx' for k in ks)+'] <;> ' if ks else '')+'grind only']
    lines += ['',f'#print axioms order{h}_relations','end A401119.SubgroupAgreement','']
    (ROOT/f'Order{h}Reduced.lean').write_text('\n'.join(lines))

for row in json.loads((ROOT/'subgroup-certificates.json').read_text()):
    if not sys.argv[1:] or str(row['h']) in sys.argv[1:]:
        generate(row)
