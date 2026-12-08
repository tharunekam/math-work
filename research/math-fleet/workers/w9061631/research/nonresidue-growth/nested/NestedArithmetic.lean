import Lean

/-! Two linear divisibility conditions express exactly the original nested
Sierpiński obstruction. The complementary parameter is positive throughout. -/
namespace Sierpinski.NestedArithmetic

def witness (p s d : Nat) : Prop :=
  0<s ∧ 0<d ∧ d∣s*p+1 ∧ (5*s∣d+1 ∨ 5*s∣p+d)

def isLinear (p s t : Nat) : Prop :=
  5*s*t ∣ s*p+t+1 ∨ 5*s*t ∣ (s+t)*p+1

private theorem scale (m t u : Nat) (ht : 0<t) :
    m∣u ↔ m*t∣t*u := by
  rw [Nat.mul_comm m t]
  exact ⟨Nat.mul_dvd_mul_left t,Nat.dvd_of_mul_dvd_mul_left ht⟩

private theorem formulas {p s t d : Nat} (ht : 0<t) (he : t*d=s*p+1) :
    (5*s∣d+1 ∨ 5*s∣p+d) ↔ isLinear p s t := by
  have one : s*p+t+1=t*(d+1) := by
    calc
      s*p+t+1 = s*p+1+t := by omega
      _ = t*d+t := by rw [←he]
      _ = t*(d+1) := by simp only [Nat.mul_add,Nat.mul_one]
  have two : (s+t)*p+1=t*(p+d) := by
    calc
      (s+t)*p+1 = t*p+(s*p+1) := by rw [Nat.add_mul]; omega
      _ = t*p+t*d := by rw [←he]
      _ = t*(p+d) := (Nat.mul_add _ _ _).symm
  unfold isLinear
  rw [one,two]
  exact or_congr (scale _ _ _ ht) (scale _ _ _ ht)

/-- Each linear class guarantees divisibility by the complementary parameter. -/
theorem complementary_divides {p s t : Nat} (hl : isLinear p s t) : t∣s*p+1 := by
  have hmt : t∣5*s*t := Nat.dvd_mul_left t _
  rcases hl with h | h
  · have hd := Nat.dvd_trans hmt h
    rw [show s*p+t+1=(s*p+1)+t by omega] at hd
    exact (Nat.dvd_add_iff_left (Nat.dvd_refl t)).mpr hd
  · have hd := Nat.dvd_trans hmt h
    rw [show (s+t)*p+1=(s*p+1)+t*p by rw [Nat.add_mul]; omega] at hd
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right t p)).mpr hd

/-- Convert a nested divisor into its complementary affine progression. -/
theorem to_linear {p s d : Nat} (hw : witness p s d) :
    ∃ t : Nat, 0<t ∧ t*d=s*p+1 ∧ isLinear p s t := by
  obtain ⟨_,_,⟨t,h⟩,good⟩ := hw
  have ht : 0<t := by
    cases t with
    | zero => simp at h
    | succ q => exact Nat.zero_lt_succ q
  have he : t*d=s*p+1 := (Nat.mul_comm _ _).trans h.symm
  exact ⟨t,ht,he,(formulas ht he).mp good⟩

/-- Every positive solution of either linear congruence produces the
literal nested divisor in the original registered statement. -/
theorem of_linear {p s t : Nat} (hs : 0<s) (ht : 0<t) (hl : isLinear p s t) :
    ∃ d : Nat, t*d=s*p+1 ∧ witness p s d := by
  obtain ⟨d,hd⟩ := complementary_divides hl
  have hpos : 0<d := by
    cases d with
    | zero => simp at hd
    | succ q => exact Nat.zero_lt_succ q
  exact ⟨d,hd.symm,hs,hpos,⟨t,hd.trans (Nat.mul_comm _ _)⟩,(formulas ht hd.symm).mpr hl⟩

theorem nested_iff_linear (p : Nat) :
    (∃ s d, witness p s d) ↔ (∃ s t : Nat, 0<s ∧ 0<t ∧ isLinear p s t) := by
  constructor
  · rintro ⟨s,d,hw⟩
    obtain ⟨t,ht,_,hl⟩ := to_linear hw
    exact ⟨s,t,hw.1,ht,hl⟩
  · rintro ⟨s,t,hs,ht,hl⟩
    obtain ⟨d,_,hw⟩ := of_linear hs ht hl
    exact ⟨s,d,hw⟩

end Sierpinski.NestedArithmetic
