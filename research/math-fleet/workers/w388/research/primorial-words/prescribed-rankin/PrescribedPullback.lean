prelude
import WheelMultiplier

namespace W388PrescribedPullback

open WheelTranslation

/-- Multiplication by a unit gives an explicit inverse image of a row. -/
theorem representative (p B u v r : Int) (bezout : u*B+v*p=1) :
    p ∣ B*(u*r)-r := by
  refine ⟨-(v*r), ?_⟩
  have e := congrArg (fun x : Int => x*r) bezout
  change (u*B+v*p)*r=1*r at e
  rw [Int.add_mul, Int.one_mul] at e
  have e₁ : (u*B)*r=B*(u*r) := by rw [Int.mul_comm u B, Int.mul_assoc]
  have e₂ : (v*p)*r=p*(v*r) := by rw [Int.mul_comm v p, Int.mul_assoc]
  rw [e₁,e₂] at e
  rw [Int.mul_neg]
  omega

theorem pulled_row (p B u v r z : Int) (bezout : u*B+v*p=1) :
    p ∣ B*z-r ↔ p ∣ z-u*r := by
  have phase : p ∣ B*(u*r)+(-r) := by
    simpa only [Int.sub_eq_add_neg] using representative p B u v r bezout
  calc
    (p ∣ B*z-r) ↔ p ∣ B*z-B*(u*r) := by
      simpa only [Int.sub_eq_add_neg] using
        same_class p (B*(u*r)) (B*z) (-r) phase
    _ ↔ p ∣ B*(z-u*r) := by rw [Int.mul_sub]
    _ ↔ p ∣ z-u*r :=
      cancel_sieve_factor p B u v p (z-u*r) bezout ⟨1, (Int.mul_one p).symm⟩

/-- A discarded divisor row that spares one marked point spares the progression. -/
theorem divisor_row_spares_progression (p B r marked z : Int) (divides : p ∣ B)
    (safe : ¬p ∣ B*marked-r) : ¬p ∣ B*z-r := by
  intro hit
  apply safe
  obtain ⟨k,hk⟩ := divides
  have delta : p ∣ B*(marked-z) := by
    refine ⟨k*(marked-z), ?_⟩
    rw [hk, Int.mul_assoc]
  have sum := Int.dvd_add delta hit
  have id : B*(marked-z)+(B*z-r)=B*marked-r := by rw [Int.mul_sub]; omega
  exact id ▸ sum

/-- Exact survivor sets pull back through a progression while omitting all
    labels dividing its step. The marked anchor certifies the discarded rows. -/
theorem exact_survivors_without_divisors
    (B s : Int) (active interval mark : Int → Prop) (row u v : Int → Int)
    (units : ∀ p, active p → ¬p ∣ B → u p*B+v p*p=1)
    (anchor_in : interval s) (anchor_marked : mark s)
    (seed : ∀ z, interval z → (mark z ↔ ∀ p, active p → ¬p ∣ B*z-row p)) :
    ∀ z, interval z →
      (mark z ↔ ∀ p, active p → ¬p ∣ B → ¬p ∣ z-u p*row p) := by
  intro z hz
  constructor
  · intro h p hp hn hhit
    exact ((seed z hz).1 h p hp)
      ((pulled_row p B (u p) (v p) (row p) z (units p hp hn)).2 hhit)
  · intro h
    apply (seed z hz).2
    intro p hp
    cases Classical.em (p ∣ B) with
    | inl hd =>
      exact divisor_row_spares_progression p B (row p) s z hd
        ((seed s anchor_in).1 anchor_marked p hp)
    | inr hn =>
      exact fun hhit => h p hp hn
        ((pulled_row p B (u p) (v p) (row p) z (units p hp hn)).1 hhit)

#print axioms representative
#print axioms pulled_row
#print axioms divisor_row_spares_progression
#print axioms exact_survivors_without_divisors

end W388PrescribedPullback
