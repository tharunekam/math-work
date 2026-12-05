"""Render validated graph certificates as independently checked four-row blocks."""
import argparse
import json
from pathlib import Path

from audit_rows import audit


def lean_list(values):
    return '[' + ','.join(map(str, values)) + ']'


def lean_action(value):
    if value is None:
        return '.previous 0'
    if isinstance(value, int):
        return f'.previous {value}'
    if isinstance(value, dict):
        return f".copy {value['row']} {lean_list(value['labels'])}"
    return f'.ring {value[0]} {value[-1]} {lean_list(value)}'


def lookup(lo, hi):
    if hi-lo == 1:
        return f'row{lo}'
    mid = (lo+hi)//2
    return f'(if i < {mid} then {lookup(lo,mid)} else {lookup(mid,hi)})'


JOIN = '''private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step'''


def render(bound, rows):
    audit(rows, bound)
    lines = ['import RowCertificate', '', f'namespace W402.Bound{bound}', '', 'open SimpleGraph', '',
             'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']
    for idx, (order, edges, pivot, seen, actions) in enumerate(rows):
        pairs = lean_list(f'({a},{b})' for a,b in edges)
        choices = lean_list(lean_action(action) for action in actions)
        lines.extend([f'private def row{idx} : SearchRow :=',
                      f'  ⟨{order},{pairs},{pivot},{lean_list(seen)},{choices}⟩', ''])
    lines.extend(['private def db (i : ℕ) : SearchRow :=', '  ' + lookup(0,len(rows)), '', JOIN, ''])
    block_count = 0
    def verify(lo, hi):
        nonlocal block_count
        name = f'block{block_count}'
        block_count += 1
        if hi-lo <= 4:
            proof = 'by decide +kernel'
        else:
            mid = (lo+hi)//2
            left, right = verify(lo,mid), verify(mid,hi)
            proof = (f'join (P := fun i => rowValid db {bound} i = true) '
                     f'(offset := {lo}) (left := {mid-lo}) (right := {hi-mid}) {left} {right}')
        lines.extend([f'private theorem {name} : ∀ j : Fin {hi-lo}, rowValid db {bound} ({lo}+j.val) = true :=',
                      '  '+proof, ''])
        return name

    proof = verify(0,len(rows))
    lines.extend([f'private theorem verified (i : Fin {len(rows)}) : rowValid db {bound} i = true := by',
                  f'  simpa using {proof} i', '',
                  'theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]',
                  '    (M : Finset V) (many : 3 ≤ Fintype.card V)',
                  f'    (cap : Fintype.card V ≤ {bound}) (few : M.card ≤ 2) (floor : ∀ x, 2 ≤ G.degree x)',
                  '    (ordinary : ∀ x ∉ M, 3 ≤ G.degree x) : Dyadic G :=',
                  f'  conclude G M many cap few floor ordinary db {len(rows)} {len(rows)-1} (by decide) rfl rfl verified',
                  '', f'end W402.Bound{bound}', ''])
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int)
    parser.add_argument('input',type=Path)
    parser.add_argument('output',type=Path)
    args = parser.parse_args()
    args.output.write_text(render(args.bound,json.loads(args.input.read_bytes())))
