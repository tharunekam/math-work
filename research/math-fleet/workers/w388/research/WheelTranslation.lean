prelude
import Init.Omega
import Init.Data.Int.Lemmas
import Init.Data.Int.DivMod.Lemmas

namespace WheelTranslation

/-- Two surviving endpoints with no survivor strictly between them. -/
def Gap (W : Int → Prop) (a b : Int) : Prop :=
  a < b ∧ W a ∧ W b ∧ ∀ z, a < z → z < b → ¬W z

def Periodic (P : Int) (W : Int → Prop) : Prop :=
  ∀ z t, W (z+t*P) ↔ W z

/-- An explicit translate that sends the chosen center to zero modulo q. -/
theorem center_multiple (P q u v a : Int) (bezout : u*P+v*q=1) :
    q ∣ a+(-a*u)*P := by
  refine ⟨a*v,?_⟩
  calc
    a+(-a*u)*P = a*(1-u*P) := by
      rw [Int.mul_sub,Int.mul_one,Int.sub_eq_add_neg,Int.neg_mul,Int.neg_mul,Int.mul_assoc]
    _ = a*(v*q) := by
      have e : 1-u*P=v*q := by omega
      rw [e]
    _ = (a*v)*q := (Int.mul_assoc _ _ _).symm
    _ = q*(a*v) := Int.mul_comm _ _

theorem same_class (q a b s : Int) (ha : q ∣ a+s) :
    q ∣ b+s ↔ q ∣ b-a := by
  constructor
  · intro hb
    have hh:=Int.dvd_sub hb ha
    have eq : b+s-(a+s)=b-a := by omega
    rwa [eq] at hh
  · intro hb
    have hh:=Int.dvd_add hb ha
    have eq : b-a+(a+s)=b+s := by omega
    rwa [eq] at hh

theorem period_divisors (Q : Int → Prop) (P : Int) (contains : ∀ p, Q p → p ∣ P) :
    Periodic P (fun z => ∀ p, Q p → ¬ p ∣ z) := by
  intro z t
  have one (p : Int) (hp : Q p) : p ∣ z+t*P ↔ p ∣ z := by
    obtain ⟨k,hk⟩:=contains p hp
    have h : p ∣ (0:Int)+t*P := by
      refine ⟨t*k,?_⟩
      rw [hk,Int.zero_add]
      exact Int.mul_left_comm _ _ _
    simpa using same_class p 0 z (t*P) h
  constructor <;> intro survive p hp
  · exact fun div => survive p hp ((one p hp).2 div)
  · exact fun div => survive p hp ((one p hp).1 div)

/-- Translate a run in one residue class to a gap after adjoining q.
Both endpoints and every intermediate old-wheel survivor are accounted for. -/
theorem realize_gap (W : Int → Prop) (P q u v a l r : Int)
    (period : Periodic P W) (bezout : u*P+v*q=1)
    (order : l<r) (hl : W l) (hr : W r)
    (left : ¬ q ∣ l-a) (right : ¬ q ∣ r-a)
    (inside : ∀ z, l<z → z<r → W z → q ∣ z-a) :
    ∃ t : Int, Gap (fun z => W z ∧ ¬q ∣ z) (l+t*P) (r+t*P) := by
  let t := -a*u
  have h : q ∣ a+t*P := center_multiple P q u v a bezout
  refine ⟨t,by omega,⟨(period l t).2 hl,fun hit => left ((same_class q a l _ h).1 hit)⟩,
    ⟨(period r t).2 hr,fun hit => right ((same_class q a r _ h).1 hit)⟩,?_⟩
  rintro z lo hi ⟨hz,hq⟩
  let y := z-t*P
  have eq : y+t*P=z := by dsimp [y]; omega
  have w : W y := (period y t).1 (eq.symm ▸ hz)
  have hit:=inside y (by dsimp [y]; omega) (by dsimp [y]; omega) w
  exact hq (eq ▸ (same_class q a y _ h).2 hit)

end WheelTranslation

#print axioms WheelTranslation.center_multiple
#print axioms WheelTranslation.same_class
#print axioms WheelTranslation.period_divisors
#print axioms WheelTranslation.realize_gap
