"""Assemble the analytic triangle-free case with its 23-row triangle certificate."""
import argparse
import json
from pathlib import Path
import re

from audit_quotient_source import verify


TARGET = 'Erdos64.erdos_64.R4.H1.R1.H1.R1.H1'
STATEMENT = 'OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1'
LAYERS = ('LeafPaths', 'LeafCore', 'SecondLayer', 'LeafCounting', 'LeafSparse',
          'ExteriorBalance', 'TriangleFreeCase', 'TriangleNine')


def without_imports(text):
    lines = text.splitlines(keepends=True)
    while lines and (not lines[0].strip() or lines[0].startswith('import ')):
        lines.pop(0)
    return ''.join(lines).rstrip()


def assemble(worker):
    source = (worker/'subgraph'/'proofs'/(TARGET+'.lean')).read_text()
    common, raw_rows = source.split('\nnamespace W141\n\n\nprivate def cardRow0', 1)
    raw_rows = 'private def cardRow0' + raw_rows
    rows = re.findall(r'^private def cardRow\d+ : QuotientRow :=\n  ⟨[^\n]*⟩', raw_rows, re.M)
    checks = re.findall(r'^set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
                        r'private theorem checkedRow\d+ : quotientOK representative \d+ = true'
                        r' := by decide \+kernel$', raw_rows, re.M)
    if len(rows) != 35 or len(checks) != 35:
        raise ValueError('unexpected source certificate')
    count = 23
    pieces = ['import TriangleFreeCase\nimport TriangleNine\n'
              'import Mathlib.Data.Fintype.Basic\nimport Mathlib.Tactic.FinCases',
              '/-! The triangle-free-root proof and finite certificate for graphs containing a triangle. -/',
              'namespace W141.Hybrid\n\nopen SimpleGraph', *rows[:count],
              'private def representatives : Array QuotientRow := #[\n'+
              ', '.join('cardRow'+str(i) for i in range(count))+'\n]',
              'private def representative (i : ℕ) := representatives.getD i default',
              *checks[:count],
              'private theorem checkedRows (i : Fin 23) : quotientOK representative i = true := by\n'
              '  fin_cases i\n'+'\n'.join('  · exact checkedRow'+str(i) for i in range(count)),
              f'theorem finiteCase : {STATEMENT} := by\n'
              '  intro V G _ _ _ regular square lower upper\n'
              '  by_contra eight\n'
              '  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)\n'
              '  have tri : ∃ p q, G.Adj v p ∧ G.Adj v q ∧ G.Adj p q := by\n'
              '    by_contra missing\n'
              '    apply eight\n'
              '    apply LeafPaths.triangle_free_vertex_forces_eight G v regular square _ upper\n'
              '    intro p q vp pq vq\n'
              '    exact missing ⟨p, q, vp, vq, pq⟩\n'
              '  obtain ⟨p, q, vp, vq, pq⟩ := tri\n'
              '  exact quotient_from_triangle G regular upper square eight representative 23 22 '
              '(by decide) rfl rfl checkedRows vp vq pq',
              'end W141.Hybrid']
    module = '\n\n'.join(pieces)+'\n'
    (worker/'lean'/'TriangleHybrid.lean').write_text(module)
    helpers = [without_imports((worker/'lean'/(name+'.lean')).read_text()) for name in LAYERS]
    intro = re.sub(r'/-!.*?-/', '/-! A triangle-free vertex forces an eight-cycle at these orders. '
                   'For the remaining case, name a triangle and its six distinct external neighbors, '
                   'then check every extension through 23 finite representatives. -/', common, count=1,
                   flags=re.S)
    proof = '\n\n'.join([intro.rstrip(), *helpers, without_imports(module),
                         f'theorem OMA.solution : {STATEMENT} := W141.Hybrid.finiteCase'])+'\n'
    output = worker/'hybrid'/'proofs'/(TARGET+'.lean')
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(proof)
    return verify(output, triangle_root=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('worker', type=Path)
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    result = json.dumps(assemble(args.worker), indent=2)+'\n'
    if args.receipt:
        args.receipt.write_text(result)
    print(result, end='')
