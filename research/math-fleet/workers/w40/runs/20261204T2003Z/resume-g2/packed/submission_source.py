"""Assemble the single-file exact coloring target from the signed tree certificates."""
from pathlib import Path
import argparse

HERE = Path(__file__).resolve().parent
S = HERE.parent / 'semantics'
R = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1'
NAMESPACE = 'OMA.R_' + R.replace('.', '_')
MOD = 'OMAReductions.R_' + R.replace('.', '_')

def body(p):
    return '\n'.join(line for line in p.read_text().splitlines()
                    if not line.startswith(('import ', '#print axioms'))) + '\n'

def make(standalone=False, conditional=False, compute=False, sequential=False):
    if sequential and (compute or conditional):
        raise ValueError('Sequential mode constructs the unconditional four-case theorem.')
    out = ('import Init' if standalone else 'import ' + MOD) + '\n\n'
    out += body(HERE / 'CandidateCNF.lean')
    for name in ('CanonicalCNF', 'Colors', 'Atoms', 'Rules', 'FinalBridge'):
        source = body(S / (name + '.lean'))
        if name == 'Atoms':
            source = source.split('def encodeClause')[0] + 'end W40Atoms\n'
        if name == 'Rules':
            source = source.split('def allValid')[0] + 'end W40Rules\n'
        out += source.replace('Std.Sat.CNF', 'W40Certificate.CNF')
    for p in ('PBoard.lean','PRows.lean','PCheck.lean','../pruned/NumeralTrees.lean','DecodeTree.lean'):
        out += body(HERE / p)
    out += '''
namespace W40Integration
open W40Cases W40PackedBoard W40Numerals W40Certificate

def runCase (first second : Bool) (src : Tape) (fuel : Nat) :=
  certificateCheck src fuel (caseCNF first second).clauses.toList 32

theorem fromCase {first second : Bool} {src : Tape} {fuel : Nat}
    (done_ : runCase first second src fuel = true) (v : Nat → Bool) :
    ¬ CNF.Sat v (caseCNF first second) := by
  intro hv
  apply certificateCheck_sound done_ v
  intro c hc
  have hc' := Array.all_eq_true_iff_forall_mem.mp hv c (Array.mem_toList_iff.mp hc)
  obtain ⟨⟨k,b⟩,hm,he⟩ := List.any_eq_true.mp hc'
  exact ⟨(k,b),hm,by simpa using he⟩
'''
    cases = [('true','true',31),('true','false',31),('false','true',31),('false','false',32)]
    goals = [f'runCase {a} {b} h{i} {n} = true' for i,(a,b,n) in enumerate(cases,1)]
    if compute:
        return out + 'end W40Integration\n\nopen W40Numerals W40Integration\n' + '\n'.join(
            f'def run{i} : Bool := {g.removesuffix(" = true")}' for i,g in enumerate(goals,1)) + '\n'
    if sequential:
        all_cases = ' ∧ '.join('(' + goal + ')' for goal in goals)
        out += f'\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\ntheorem checkedCases : {all_cases} := by\n'
        out += '  constructor\n  · decide +kernel\n' * 3 + '  · decide +kernel\n'
    elif not conditional:
        for i,g in enumerate(goals,1):
            out += f'\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\ntheorem checked{i} : {g} := by decide +kernel\n'
    out += '\ntheorem allClosed ' + (''.join(f'(checked{i} : {g}) ' for i,g in enumerate(goals,1)) if conditional else '') + ''': ∀ a b v, ¬ CNF.Sat v (caseCNF a b) := by
  intro a b
  cases a <;> cases b
  · exact fromCase checked4
  · exact fromCase checked3
  · exact fromCase checked2
  · exact fromCase checked1
end W40Integration
'''
    if sequential:
        for i, projection in enumerate(['.1', '.2.1', '.2.2.1', '.2.2.2'], 1):
            out = out.replace(f'exact fromCase checked{i}\n', f'exact fromCase checkedCases{projection}\n')
    if standalone:
        raw = (HERE.parent.parent / 'checker/inputs/reductions' / (R + '.lean')).read_text()
        start = raw.index('def H1 : Prop :=')
        out += '\nnamespace ' + NAMESPACE + '\n' + raw[start:raw.index('\n/--', start)] + '\nend ' + NAMESPACE + '\n'
    if conditional:
        out += '\nopen W40Numerals W40Integration in\ntheorem W40Integration.conditional '
        out += ''.join(f'(c{i} : {g}) ' for i,g in enumerate(goals,1))
        out += f': {NAMESPACE}.H1 := W40Cases.outcome_of_cases_unsat (allClosed c1 c2 c3 c4)\n'
    else:
        out += f'\ntheorem OMA.solution : {NAMESPACE}.H1 := W40Cases.outcome_of_cases_unsat W40Integration.allClosed\n'
    return out

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--standalone', action='store_true')
    parser.add_argument('--conditional', action='store_true')
    parser.add_argument('--sequential', action='store_true')
    args = parser.parse_args()
    args.output.write_text(make(args.standalone, args.conditional, sequential=args.sequential))
