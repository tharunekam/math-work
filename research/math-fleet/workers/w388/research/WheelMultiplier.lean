prelude
import WheelTranslation

namespace WheelTranslation

/-- An inverse for q modulo P also preserves divisibility by every divisor of P. -/
theorem cancel_sieve_factor (P q u v d z : Int)
    (bezout : u*q+v*P=1) (old : d∣P) : d∣q*z ↔ d∣z := by
  constructor
  · intro hq
    obtain ⟨a,ha⟩:=hq
    obtain ⟨b,hb⟩:=old
    refine ⟨u*a+v*(b*z),?_⟩
    calc
      z = (u*q+v*P)*z := by rw [bezout,Int.one_mul]
      _ = u*(q*z)+v*(P*z) := by rw [Int.add_mul,Int.mul_assoc,Int.mul_assoc]
      _ = u*(d*a)+v*(d*(b*z)) := by rw [ha,hb,Int.mul_assoc]
      _ = d*(u*a+v*(b*z)) := by rw [Int.mul_add,Int.mul_left_comm u d a,Int.mul_left_comm v d (b*z)]
  · rintro ⟨a,ha⟩
    exact ⟨q*a,by rw [ha,Int.mul_left_comm]⟩

theorem multiplier_preserves_sieve (Q : Int → Prop) (P q u v : Int)
    (old : ∀ p, Q p → p∣P) (bezout : u*q+v*P=1) (z : Int) :
    (∀ p, Q p → ¬p∣q*z) ↔ (∀ p, Q p → ¬p∣z) := by
  constructor <;> intro h p hp
  · exact fun hz => h p hp ((cancel_sieve_factor P q u v p z bezout (old p hp)).2 hz)
  · exact fun hz => h p hp ((cancel_sieve_factor P q u v p z bezout (old p hp)).1 hz)

/-- Necessity and sufficiency with the translating phase fixed. This includes
intervals with no interior old survivor and intervals with multiple deletions. -/
theorem translated_gap_iff (W : Int → Prop) (P q t a l r : Int)
    (per : Periodic P W) (phase : q∣a+t*P) :
    Gap (fun z => W z ∧ ¬q∣z) (l+t*P) (r+t*P) ↔
    l<r ∧ W l ∧ W r ∧ ¬q∣l-a ∧ ¬q∣r-a ∧
      ∀ z, l<z → z<r → W z → q∣z-a := by
  constructor
  · rintro ⟨lt,⟨hl,al⟩,⟨hr,ar⟩,inside⟩
    refine ⟨by omega,(per l t).1 hl,(per r t).1 hr,
      fun h => al ((same_class q a l _ phase).2 h),
      fun h => ar ((same_class q a r _ phase).2 h),?_⟩
    intro z lo hi hz
    by_cases d : q∣z+t*P
    · exact (same_class q a z _ phase).1 d
    · exact False.elim (inside (z+t*P) (by omega) (by omega) ⟨(per z t).2 hz,d⟩)
  · rintro ⟨lt,hl,hr,al,ar,inside⟩
    refine ⟨by omega,⟨(per l t).2 hl,fun d => al ((same_class q a l _ phase).1 d)⟩,
      ⟨(per r t).2 hr,fun d => ar ((same_class q a r _ phase).1 d)⟩,?_⟩
    rintro z lo hi ⟨hz,zd⟩
    let y:=z-t*P
    have eq : y+t*P=z := by dsimp [y]; omega
    have wy : W y := (per y t).1 (eq.symm ▸ hz)
    have hit:=inside y (by dsimp [y]; omega) (by dsimp [y]; omega) wy
    exact zd (eq ▸ (same_class q a y _ phase).2 hit)

end WheelTranslation
#print axioms WheelTranslation.cancel_sieve_factor
#print axioms WheelTranslation.multiplier_preserves_sieve
#print axioms WheelTranslation.translated_gap_iff
