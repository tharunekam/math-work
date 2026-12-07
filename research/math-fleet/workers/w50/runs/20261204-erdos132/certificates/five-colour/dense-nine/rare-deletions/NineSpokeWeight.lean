module
prelude
public import Init.Data.Nat.Lemmas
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
  have hb : w.b≤largest w := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hc : w.c≤largest w := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  by_cases n0 : n=0
  · subst n
    simpa [score,unit] using ha
  by_cases n1 : n=1
  · subst n
    simpa [score,unit] using hb
  by_cases n2 : n=2
  · subst n
    simpa [score,unit] using hc
  · simp [score,unit,n0,n1,n2]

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
    unfold score
    omega
  have last := last_edge_bound w edge
  unfold level
  omega

end Erdos132.NineSpokeWeight
#print axioms Erdos132.NineSpokeWeight.last_edge_bound
#print axioms Erdos132.NineSpokeWeight.one_high
