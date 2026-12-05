"""Emit a closed arithmetic version requiring only the Lean bootstrap prelude."""
import runpy
from pathlib import Path

d = Path(__file__).resolve().parent
a = runpy.run_path(str(d/'generate_guard.py'))
def fold(op, xs, identity):
    result=identity
    for x in reversed(list(xs)): result=f'({op} {x} {result})'
    return result
def lookup(name,numbers):
    return f'def {name} (i : Nat) : Nat :=\n  match i with\n' + ''.join(f'  | {i} => {v}\n' for i,v in enumerate(numbers) if v) + '  | _ => 0\n'
def weighted(row,sign):
    return fold('Nat.add',[f'(Nat.mul {v*sign} (w {i}))' for i,v in enumerate(row) if v*sign>0],'0')
def linearguard(row,strong):
    lhs=weighted(row,-1);rhs=weighted(row,1)
    return f'(Nat.ble {"(Nat.succ "+lhs+")" if strong else lhs} {rhs})'

s='''prelude
import Init.Prelude

namespace VegaC00Primitive

noncomputable section

def both : Bool → Bool → Bool | true, b => b | false, _ => false
def either : Bool → Bool → Bool | true, _ => true | false, b => b
def no : Bool → Bool | false => true | true => false
def bit (m j : Nat) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 j)) 2) 1
def every (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun j v => both v (p j)) n
def tabulateSum (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun j v => Nat.add v (f j)) n
def choose (b : Bool) (value : Nat) : Nat := match b with | true => value | false => 0

def cross (p t : Nat) : Bool :=
  either (both (either (Nat.beq t 0) (Nat.beq t 3)) (Nat.ble p 1))
    (either (both (either (Nat.beq t 4) (Nat.beq t 1)) (both (Nat.ble 2 p) (Nat.ble p 3)))
      (both (either (Nat.beq t 2) (Nat.beq t 5)) (Nat.ble 4 p)))
def four (x a b c d : Nat) : Bool :=
  either (Nat.beq x a) (either (Nat.beq x b) (either (Nat.beq x c) (Nat.beq x d)))
def outer (a b : Nat) : Bool :=
  either (both (both (Nat.ble a 5) (Nat.ble b 5))
    (either (Nat.beq (Nat.mod (Nat.add a 1) 6) b) (Nat.beq (Nat.mod (Nat.add b 1) 6) a)))
    (either (both (Nat.beq a 6) (four b 0 4 2 7))
    (either (both (Nat.beq b 6) (four a 0 4 2 7))
    (either (both (Nat.beq a 7) (four b 3 1 5 6)) (both (Nat.beq b 7) (four a 3 1 5 6)))))
def edge (x y : Nat) : Bool :=
  match Nat.ble x 4, Nat.ble y 4 with
  | true, true =>
    let r := Nat.mod (Nat.sub (Nat.add y 5) x) 5
    both (Nat.ble 2 r) (Nat.ble r 3)
  | true, false => cross x (Nat.sub y 5)
  | false, true => cross y (Nat.sub x 5)
  | false, false => outer (Nat.sub x 5) (Nat.sub y 5)
'''
for key,name in [('adj','rowMask'),('c','capacity0'),('u','uniform'),('s0','half0'),('su','halfU')]:
    s+=lookup(name,a[key])
s+='''
def equalBool : Bool → Bool → Bool | true,b => b | false,b => no b
def agreement : Bool := every 13 (fun i => every 13 (fun j => equalBool (edge i j) (bit (rowMask i) j)))
def energy (w z : Nat → Nat) : Nat :=
  tabulateSum 13 (fun i => tabulateSum 13 (fun j => choose (edge i j) (Nat.mul (w i) (z j))))
def mass (w : Nat → Nat) (m : Nat) : Nat :=
  tabulateSum 13 (fun i => choose (bit m i) (w i))
def canAdd (m i : Nat) : Bool := every 13 (fun j => no (both (bit m j) (edge i j)))
/-- At step i the mask contains only previously processed vertices above i.
The first branch omits i. The second inserts it if it has no selected neighbor. -/
def sumIndependent (leaf : Nat → Nat) (n m : Nat) : Nat :=
  Nat.rec leaf (fun i previous mask =>
    let omitted := previous mask
    match canAdd mask i with
    | false => omitted
    | true => Nat.add omitted (previous (Nat.add mask (Nat.pow 2 i)))) n m

def bad (m : Nat) : Nat := choose (no (both (Nat.ble (mass capacity0 m) 2) (Nat.ble (mass uniform m) 5))) 1
'''
for name,rows,tests in [('baseC',a['base'],[False]*38),('baseU',a['base'],a['strict']),('lowBoth',a['low'],[True]*5)]:
    s+=f'def {name} (w : Nat → Nat) : Bool :=\n  '+fold('both',[linearguard(row,strict) for row,strict in zip(rows,tests,strict=True)],'true')+'\n'
s+='''
theorem original_adjacency_table : Eq agreement true := rfl
theorem all_base_and_low_guards : Eq
    (both (baseC capacity0) (both (baseU uniform) (both (lowBoth capacity0) (lowBoth uniform)))) true := rfl
theorem endpoint_capacity : Eq (every 13 (fun i => both
    (Nat.ble (half0 i) (Nat.mul 2 (capacity0 i))) (Nat.ble (halfU i) 2))) true := rfl
theorem endpoint_masses : Eq (tabulateSum 13 capacity0) 5 := rfl
theorem uniform_mass : Eq (tabulateSum 13 uniform) 13 := rfl
theorem first_half_mass : Eq (tabulateSum 13 half0) 5 := rfl
theorem second_half_mass : Eq (tabulateSum 13 halfU) 13 := rfl
theorem full_cc : Eq (energy capacity0 capacity0) 10 := rfl
theorem full_cu : Eq (energy capacity0 uniform) 23 := rfl
theorem full_uc : Eq (energy uniform capacity0) 23 := rfl
theorem full_uu : Eq (energy uniform uniform) 56 := rfl
theorem half_cc : Eq (energy half0 half0) 4 := rfl
theorem half_cu : Eq (energy half0 halfU) 6 := rfl
theorem half_uc : Eq (energy halfU half0) 6 := rfl
theorem half_uu : Eq (energy halfU halfU) 24 := rfl
'''
# These two closed recursion checks are separated from the energy evaluations for reproducibility.
s+='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 4000000 in\n'
s+='theorem count_independent : Eq (sumIndependent (fun _ => 1) 13 0) 177 := rfl\n'
s+='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 4000000 in\n'
s+='theorem no_bad_independent : Eq (sumIndependent bad 13 0) 0 := rfl\n'
s+='end\nend VegaC00Primitive\n'
import re
for n in re.findall(r'^theorem (\w+)',s,re.M): s+='#print axioms VegaC00Primitive.'+n+'\n'
(d/'C00PrimitiveGuard.lean').write_text(s)
