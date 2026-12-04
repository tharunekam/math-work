#!/usr/bin/env python3
"""Bind the weighted terminal literals to the corresponding Boolean word."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INST = ROOT/'c3333-counter-template-instances-v1/CounterTemplateInstances35Review.lean'
TERM = ROOT/'c3333-counter-terminals-v1/CounterTerminals35Review.lean'
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(INST.read_bytes()) == '16499133494777b37f836b060c755758418cc3cf2de8f231e2d841f20c16589a'
assert sha(TERM.read_bytes()) == '3ac1fd4516a1489047640c4daedaf5569bdafcc61a84054447516288e46589d2'
terms = {}
body = '''import CounterTemplateInstances35Review
import CounterTerminals35Review

open Std.Sat
namespace Packing35.CounterBlockSemanticsReview
open SignedGateAssemblyReview CounterLedgerConservationReview CounterTemplateInstancesReview
universe u
variable {α : Type u}

private theorem vappend (a : α → Bool) (xs ys : List (Signed α)) :
    value a (xs ++ ys) = value a xs + value a ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih, Nat.add_assoc]

private theorem mappedCopies (a : α → Bool) (f : Signed ℕ → Signed α)
    (x : Signed ℕ) (n : ℕ) :
    value a ((copies [x] n).map f) = n * CounterGatesReview.bit (literalValue a (f x)) := by
  induction n with
  | zero => simp [copies, value]
  | succ n ih =>
    simp [copies, value, ih, List.map_append, vappend, Nat.succ_mul, Nat.add_comm]
'''
for k, width in [('area',7),('axis',6)]:
    old = INST.read_text().split(f'def {k}Terminal :',1)[1].split('\n\n',1)[0]
    entries = [(int(i),int(w)) for i,w in re.findall(r'copies \[wire (\d+)\] (\d+)',old)]
    assert [w for _,w in entries] == [2**i for i in range(width)]
    out = '!['+', '.join(f'f (wire {i})' for i,_ in entries)+']'
    terms[k] = entries
    pred = '% 5 = 1' if k=='area' else '= 25'
    body += f'''
def {k}Output (f : Signed ℕ → Signed α) : Fin {width} → Signed α := {out}

theorem {k}_word (a : α → Bool) (f : Signed ℕ → Signed α) :
    value a ({k}Terminal.map f) =
      CounterTerminalsReview.{k}Word (fun i => literalValue a ({k}Output f i)) := by
  simp only [{k}Terminal, List.map_append, vappend, mappedCopies]
  change _ = {' + '.join(('' if w==1 else str(w)+' * ')+f'CounterGatesReview.bit (literalValue a (f (wire {i})))' for i,w in entries)}
  omega

def {k}Gates (f : Signed ℕ → Signed α) : CNF α :=
  assemble ((relabelLedger f {k}Ledger).map Prod.snd)

def {k}Block (f : Signed ℕ → Signed α) : CNF α :=
  {k}Gates f ++ substituteCNF ({k}Output f) CounterTerminalsReview.{k}Terminal

/-- These two conditions characterize the whole generated block on a fixed
    assignment. Different formal wires may denote the same signed literal. -/
theorem {k}_block_iff (a : α → Bool) (f : Signed ℕ → Signed α) :
    ({k}Block f).eval a = true ↔
      ({k}Gates f).eval a = true ∧ value a ({k}Boundary.map f) {pred} := by
  rw [{k}Block, CNF.eval_append, Bool.and_eq_true, CounterTerminalsReview.{k}_substitution_iff]
  constructor
  · rintro ⟨gates, terminal⟩
    have total := ({k}_substituted_conservation f a gates).trans ({k}_word a f)
    exact ⟨gates, by simpa only [total] using terminal⟩
  · rintro ⟨gates, input⟩
    have total := ({k}_substituted_conservation f a gates).trans ({k}_word a f)
    exact ⟨gates, by simpa only [total] using input⟩
'''
body += '\n'+'\n'.join('#print axioms '+k+s for k in ('area','axis') for s in ('_word','_block_iff'))+'\nend Packing35.CounterBlockSemanticsReview\n'
out = HERE/'CounterBlockSemantics35Review.lean'
if out.exists(): assert out.read_text() == body
else: out.write_text(body)
print(json.dumps({'source_sha256':sha(body.encode()),'template_source_sha256':sha(INST.read_bytes()),
                  'terminal_source_sha256':sha(TERM.read_bytes()),'terminal_wire_and_weight':terms,
                  'new_statements':4,'kernel_checked':False,'concrete_saved_slot_equalities':0},indent=2))
