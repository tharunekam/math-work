module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.MinMax
public import Init.Omega
public section

namespace Erdos132.NineSpokeWeight

structure Counts where
  a : Nat
  b : Nat
  c : Nat

def score (w p : Counts) : Nat := w.a*p.a+w.b*p.b+w.c*p.c

def unit (n : Nat) : Counts := ⟨if n=0 then 1 else 0,if n=1 then 1 else 0,if n=2 then 1 else 0⟩
def largest (w : Counts) : Nat := max w.a (max w.b w.c)

theorem last_edge_bound (w : Counts) (n : Nat) : score w (unit n) ≤ largest w := by
  have ha : w.a≤largest w := Nat.le_max_left _ _
  have hb : w.b≤largest w := Nat.le_trans (Nat.le_max_left w.b w.c) (Nat.le_max_right w.a (max w.b w.c))
  have hc : w.c≤largest w := Nat.le_trans (Nat.le_max_right w.b w.c) (Nat.le_max_right w.a (max w.b w.c))
  cases n with
  | zero => simpa [score,unit] using ha
  | succ n =>
    cases n with
    | zero => simpa [score,unit] using hb
    | succ n =>
      cases n with
      | zero => simpa [score,unit] using hc
      | succ n =>
        have z : n.succ.succ.succ ≠ 0 := by omega
        have o : n.succ.succ.succ ≠ 1 := by omega
        have t : n.succ.succ.succ ≠ 2 := by omega
        simp only [score,unit,if_neg z,if_neg o,if_neg t,Nat.mul_zero,Nat.zero_add,Nat.zero_le]

def level (w old : Counts) : Nat := (score w ⟨10,10,10⟩ - score w old - largest w + 1)/2

/-- At least one of the two exterior sites has the certified high weighted
spoke count when all three ordinary lengths have multiplicity ten or more. -/
theorem one_high (w old l r : Counts) (edge : Nat)
    (a : 10≤old.a+l.a+r.a+(unit edge).a)
    (b : 10≤old.b+l.b+r.b+(unit edge).b)
    (c : 10≤old.c+l.c+r.c+(unit edge).c) :
    level w old ≤ score w l ∨ level w old ≤ score w r := by
  have ha := Nat.mul_le_mul_left w.a a
  have hb := Nat.mul_le_mul_left w.b b
  have hc := Nat.mul_le_mul_left w.c c
  simp only [Nat.mul_add] at ha hb hc
  have needed : score w ⟨10,10,10⟩ ≤ score w old+score w l+score w r+score w (unit edge) := by
    change w.a*10+w.b*10+w.c*10 ≤ (w.a*old.a+w.b*old.b+w.c*old.c)+(w.a*l.a+w.b*l.b+w.c*l.c)+(w.a*r.a+w.b*r.b+w.c*r.c)+(w.a*(unit edge).a+w.b*(unit edge).b+w.c*(unit edge).c)
    omega
  have last := last_edge_bound w edge
  unfold level
  omega

end Erdos132.NineSpokeWeight
#print axioms Erdos132.NineSpokeWeight.last_edge_bound
#print axioms Erdos132.NineSpokeWeight.one_high
