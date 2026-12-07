prelude
import Init.Omega
import Init.Data.Nat.Dvd
import Init.RCases
import Init.ByCases
import Init.Classical

/-! Finite simultaneous assignment for disjoint triples q+r=10p in the
centered mod-five covering problem. All indices and moduli are natural numbers. -/
namespace WheelFiveSwitch

theorem small_cofactor (s m x : Nat) (positive : 0 < m)
    (large : x < 10*s) (height : 10*(s*m) < 11*x) (unit : ¬5 ∣ m) :
    m = 1 ∨ 2 ∣ s*m ∨ 3 ∣ s*m ∨ 7 ∣ s*m := by
  have small : m < 11 := by
    by_cases h : 11 ≤ m
    · have t := Nat.mul_le_mul_left s h
      rw [Nat.mul_comm s 11] at t
      omega
    · omega
  have factors : m = 1 ∨ 2 ∣ m ∨ 3 ∣ m ∨ 7 ∣ m := by
    have values : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
    rcases values with v|v|v|v|v|v|v|v|v|v <;> subst m <;>
      first | decide | exact False.elim (unit (Nat.dvd_refl _))
  rcases factors with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Nat.dvd_trans h (Nat.dvd_mul_left m s)))
  · exact Or.inr (Or.inr (Or.inl (Nat.dvd_trans h (Nat.dvd_mul_left m s))))
  · exact Or.inr (Or.inr (Or.inr (Nat.dvd_trans h (Nat.dvd_mul_left m s))))

structure Move where
  p : Nat
  q : Nat
  r : Nat
  oldP : Nat
  oldQ : Nat
  oldR : Nat
  hole : Nat

def Owns (t : Move) (s : Nat) : Prop := s=t.p ∨ s=t.q ∨ s=t.r

def Valid (N : Nat) (t : Move) : Prop :=
  t.p ≠ t.q ∧ t.p ≠ t.r ∧ t.q ≠ t.r ∧
  t.q+t.r=10*t.p ∧ 5*t.oldQ+2=5*N+t.q ∧ 5*t.oldR+2+t.r=5*N

def destination (t : Move) (s : Nat) : Nat :=
  if s=t.p then t.oldQ else if s=t.q then t.oldP else t.hole

/-- One global row function realizes every disjoint switch at once and
retains the old assignment at every modulus outside the matching. -/
theorem reassign_matching (N : Nat) (active : Move → Prop) (old : Nat → Nat)
    (valid : ∀ t, active t → Valid N t)
    (disjoint : ∀ t u s, active t → active u → Owns t s → Owns u s → t = u) :
    ∃ row : Nat → Nat,
      (∀ t, active t →
        t.oldQ%t.p = row t.p%t.p ∧ t.oldR%t.p = row t.p%t.p ∧
        t.oldP%t.q = row t.q%t.q ∧ t.hole%t.r = row t.r%t.r) ∧
      (∀ s, (∀ t, active t → ¬ Owns t s) → row s = old s) := by
  classical
  let row (s : Nat) := if h : ∃ t, active t ∧ Owns t s then
      destination (Classical.choose h) s else old s
  refine ⟨row,?_,?_⟩
  · have atMove (t : Move) (live : active t) (s : Nat) (owns : Owns t s) :
        row s = destination t s := by
      have witness : ∃ u, active u ∧ Owns u s := ⟨t,live,owns⟩
      have facts := Classical.choose_spec witness
      have eq := disjoint (Classical.choose witness) t s facts.1 live facts.2 owns
      simp only [row,dif_pos witness,eq]
    intro t ht
    obtain ⟨pq,pr,qr,total,locQ,locR⟩ := valid t ht
    have rp := atMove t ht t.p (Or.inl rfl)
    have rq := atMove t ht t.q (Or.inr (Or.inl rfl))
    have rr := atMove t ht t.r (Or.inr (Or.inr rfl))
    have gap : t.oldQ = t.oldR+2*t.p := by omega
    have joint : t.oldR%t.p = t.oldQ%t.p := by
      rw [gap,Nat.mul_comm 2 t.p,Nat.add_mul_mod_self_left]
    refine ⟨?_,?_,?_,?_⟩
    · simp [rp,destination]
    · simpa [rp,destination] using joint
    · simp [rq,destination,Ne.symm pq]
    · simp [rr,destination,Ne.symm pr,Ne.symm qr]
  · intro s out
    have empty : ¬ ∃ t, active t ∧ Owns t s := by
      rintro ⟨t,ht,owns⟩
      exact out t ht owns
    simp only [row,dif_neg empty]

#print axioms small_cofactor
#print axioms reassign_matching
end WheelFiveSwitch

