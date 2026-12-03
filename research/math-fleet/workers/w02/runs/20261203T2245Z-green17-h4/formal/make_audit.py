from pathlib import Path
from convert_rup import literal

p = Path(__file__).resolve().parent
original = p.parent.parent / 'next-target-analysis' / 'green-red-parent.lean'
cert = p.parent / 'certificate'
h4 = original.read_text().split('def H4 : Prop :=', 1)[1].split('section Helpers', 1)[0]
at_source = ('\nnamespace Green17Bridge\nprivate def sourceH4 : Prop :=' + h4 +
             'example (h : counterexampleCNF.Unsat) : sourceH4 := h4_of_unsat h\nend Green17Bridge\n')
rows = [list(map(int,line.split()[:-1])) for line in (cert/'h4.cnf').read_text().splitlines()[1:]]
with (cert/'sample.lrat').open() as trace:
    step = list(map(int,trace.readline().split()))
stop = step.index(0)
learned, hints = step[1:stop], step[stop+1:-1]
def clause(ns):
    return '[' + ','.join(map(literal,ns)) + ']'
chosen = ',\n'.join(clause(rows[h-1]) for h in hints)
single = f"""
namespace Green17Bridge
private def inputsForFirstLearned : CNF Nat := ⟨#[{chosen}]⟩
private def firstLearned : CNF.Clause Nat := {clause(learned)}
theorem firstLearnedConditional (f : Nat → Bool) (h : inputsForFirstLearned.eval f = true) :
    firstLearned.eval f = true :=
  RUP.clause_sound inputsForFirstLearned firstLearned ((List.range {len(hints)}).map (· + 1))
    (by decide +kernel) f h
#print axioms firstLearnedConditional
end Green17Bridge
"""
helper = 'theorem clause_sound (F : CNF Nat) (c : Clause) (hints : List Nat)\n    (h : propagate F.clauses c hints = true) (f : Nat → Bool) (hsat : F.eval f = true) :\n    c.eval f = true :=\n  justified f F.clauses (Array.all_eq_true_iff_forall_mem.mp hsat) c hints h\n\n'
source = (p/'KernelBridge.lean').read_text().replace('private theorem replay_false', helper + 'private theorem replay_false')
(p/'KernelAudit.lean').write_text(source + at_source
    + (p/'smoke-tail.lean.txt').read_text() + single)
