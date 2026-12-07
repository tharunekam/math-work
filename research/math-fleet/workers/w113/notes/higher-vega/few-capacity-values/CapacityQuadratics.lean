import Init
open Std Lean.Grind
namespace W113.CapacityQuadratics
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def q2 (a b c x y : R) := a*x^2+2*b*x*y+c*y^2
def q3 (a b c d e f x y z : R) := a*x^2+2*b*x*y+2*c*x*z+d*y^2+2*e*y*z+f*z^2
def Copos2 (a b c : R) := ∀ x y : R, 0 ≤ x → 0 ≤ y → 0 ≤ q2 a b c x y
def Copos3 (a b c d e f : R) := ∀ x y z : R, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ q3 a b c d e f x y z

private theorem positive_factor {a t : R} (ha : 0 < a) (h : 0 ≤ a*t) : 0 ≤ t := by
  by_cases h0 : 0 ≤ t
  · exact h0
  · have ht : t < 0 := by grind
    have := OrderedRing.mul_neg_of_pos_of_neg ha ht
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem two_squares (a b c x y : R) :
    a * q2 a b c x y = (a*x+b*y)^2 + (a*c-b^2)*y^2 := by
  unfold q2
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem three_squares (a b c d e f x y z : R) :
    a * q3 a b c d e f x y z =
    (a*x+b*y+c*z)^2 + q2 (a*d-b^2) (a*e-b*c) (a*f-c^2) y z := by
  unfold q2 q3
  grind

theorem schur_suffices {a b c d e f : R} (ha : 0 < a)
    (h : Copos2 (a*d-b^2) (a*e-b*c) (a*f-c^2)) : Copos3 a b c d e f := by
  intro x y z _ hy hz
  apply positive_factor ha
  rw [three_squares]
  have sq : 0 ≤ (a*x+b*y+c*z)^2 := OrderedRing.sq_nonneg
  have rest := h y z hy hz
  grind



def Test2 (a b c : R) : Prop := 0 ≤ a ∧ 0 ≤ c ∧ (0 ≤ b ∨ b^2 ≤ a*c)

theorem test2_suffices {a b c : R} (h : Test2 a b c) : Copos2 a b c := by
  obtain ⟨ha,hc,hb⟩ := h
  intro x y hx hy
  by_cases h₀ : 0 ≤ b
  · have ha' := OrderedRing.mul_nonneg ha (OrderedRing.sq_nonneg (a := x))
    have hc' := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a := y))
    have hxy := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h₀ hx) hy
    unfold q2
    grind
  · have hdet : b^2 ≤ a*c := hb.resolve_left h₀
    have hsq := OrderedRing.sq_pos (a := b) (by grind)
    have hp : 0 < a := by
      by_cases hzero : a = 0
      · subst a
        grind
      · grind
    apply positive_factor hp
    rw [two_squares]
    have h₁ := OrderedRing.sq_nonneg (a := a*x+b*y)
    have h₂ := OrderedRing.mul_nonneg (show 0 ≤ a*c-b^2 by grind) (OrderedRing.sq_nonneg (a := y))
    grind

theorem test2_necessary {a b c : R} (h : Copos2 a b c) : Test2 a b c := by
  have h₀ : (0:R) ≤ 0 := by grind
  have h₁ : (0:R) ≤ 1 := OrderedRing.ofNat_nonneg 1
  have ha := h 1 0 h₁ h₀
  have hc := h 0 1 h₀ h₁
  unfold q2 at ha hc
  have ha' : 0 ≤ a := by grind
  have hc' : 0 ≤ c := by grind
  refine ⟨ha',hc',?_⟩
  by_cases hb : 0 ≤ b
  · exact Or.inl hb
  · apply Or.inr
    have hneg : b < 0 := by grind
    have hsq := OrderedRing.sq_pos (a := b) (by grind)
    have hb' : 0 ≤ -b := by grind
    have hp : 0 < a := by
      by_cases hzero : a=0
      · subst a
        have htest := h (c+1) (-b) (by grind) hb'
        have hid : q2 0 b c (c+1) (-b) = (-(c+2))*b^2 := by unfold q2; grind
        have hnegative := OrderedRing.mul_neg_of_neg_of_pos (show -(c+2)<0 by grind) hsq
        grind
      · grind
    have hcheck := h (-b) a hb' ha'
    have hid : q2 a b c (-b) a = a*(a*c-b^2) := by unfold q2; grind
    rw [hid] at hcheck
    have hpos := positive_factor hp hcheck
    grind

theorem test2_iff (a b c : R) : Test2 a b c ↔ Copos2 a b c :=
  ⟨test2_suffices,test2_necessary⟩

theorem schur_iff {a b c d e f : R} (ha : 0 < a) (hb : b ≤ 0) (hc : c ≤ 0) :
    Copos3 a b c d e f ↔ Test2 (a*d-b^2) (a*e-b*c) (a*f-c^2) := by
  constructor
  · intro h
    apply test2_necessary
    intro y z hy hz
    have hby := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hb hy
    have hcz := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hc hz
    have hta : 0 ≤ a := by grind
    have htest := h (-(b*y+c*z)) (a*y) (a*z) (by grind)
      (OrderedRing.mul_nonneg hta hy) (OrderedRing.mul_nonneg hta hz)
    have hid : q3 a b c d e f (-(b*y+c*z)) (a*y) (a*z) =
        a*q2 (a*d-b^2) (a*e-b*c) (a*f-c^2) y z := by unfold q3 q2; grind
    rw [hid] at htest
    exact positive_factor ha htest
  · intro h
    exact schur_suffices ha (test2_suffices h)

#print axioms test2_iff
#print axioms schur_iff

theorem separate_pivot_iff {a b c d e f : R} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Copos3 a b c d e f ↔ (0 ≤ a ∧ Test2 d e f) := by
  constructor
  · intro h
    have h0 : (0:R) ≤ 0 := by grind
    have ha := h 1 0 0 (OrderedRing.ofNat_nonneg 1) h0 h0
    unfold q3 at ha
    refine ⟨by grind, test2_necessary ?_⟩
    intro y z hy hz
    have hrest := h 0 y z h0 hy hz
    unfold q3 at hrest
    unfold q2
    grind
  · intro ⟨ha,hrest⟩ x y z hx hy hz
    have h₁ := OrderedRing.mul_nonneg ha (OrderedRing.sq_nonneg (a:=x))
    have h₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb hx) hy
    have h₃ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hc hx) hz
    have hh := test2_suffices hrest y z hy hz
    unfold q2 at hh
    unfold q3
    grind

def PivotTest (a b c d e f : R) : Prop :=
  (0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ a ∧ Test2 d e f) ∨
  (b < 0 ∧ c < 0 ∧ 0 < a ∧ Test2 (a*d-b^2) (a*e-b*c) (a*f-c^2))

private theorem pivot_of_negative {a b c d e f : R} (h : Copos3 a b c d e f)
    (hb : b < 0) (hc : c < 0) : PivotTest a b c d e f := by
  have minor : Copos2 a b d := by
    intro x y hx hy
    have hxy := h x y 0 hx hy (by grind)
    unfold q2
    unfold q3 at hxy
    grind
  obtain ⟨ha,_,hdet⟩ := test2_necessary minor
  have hp : 0 < a := by
    have hsq := OrderedRing.sq_pos (a:=b) (by grind)
    by_cases heq : a=0
    · subst a
      grind
    · grind
  exact Or.inr ⟨hb,hc,hp,(schur_iff hp (by grind) (by grind)).mp h⟩

private theorem pivot_of_positive {a b c d e f : R} (h : Copos3 a b c d e f)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : PivotTest a b c d e f :=
  Or.inl ⟨hb,hc,(separate_pivot_iff hb hc).mp h⟩

private theorem from_pivot {a b c d e f : R} (h : PivotTest a b c d e f) :
    Copos3 a b c d e f := by
  rcases h with ⟨hb,hc,hr⟩ | ⟨_,_,ha,hr⟩
  · exact (separate_pivot_iff hb hc).mpr hr
  · exact schur_suffices ha (test2_suffices hr)

private theorem exchange_xy {a b c d e f : R} :
    Copos3 a b c d e f ↔ Copos3 d b e a c f := by
  constructor <;> intro h x y z hx hy hz
  all_goals
    have h' := h y x z hy hx hz
    unfold q3 at h' ⊢
    grind

private theorem rotate_xyz {a b c d e f : R} :
    Copos3 a b c d e f ↔ Copos3 f c e a b d := by
  constructor
  · intro h x y z hx hy hz
    have h' := h y z x hy hz hx
    unfold q3 at h' ⊢
    grind
  · intro h x y z hx hy hz
    have h' := h z x y hz hx hy
    unfold q3 at h' ⊢
    grind

def Test3 (a b c d e f : R) : Prop :=
  PivotTest a b c d e f ∨ PivotTest d b e a c f ∨ PivotTest f c e a b d

theorem test3_iff (a b c d e f : R) : Test3 a b c d e f ↔ Copos3 a b c d e f := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact from_pivot h
    · exact exchange_xy.mpr (from_pivot h)
    · exact rotate_xyz.mpr (from_pivot h)
  · intro h
    have hy := exchange_xy.mp h
    have hz := rotate_xyz.mp h
    by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ c
      · exact Or.inl (pivot_of_positive h hb hc)
      · by_cases he : 0 ≤ e
        · exact Or.inr (Or.inl (pivot_of_positive hy hb he))
        · exact Or.inr (Or.inr (pivot_of_negative hz (by grind) (by grind)))
    · by_cases hc : 0 ≤ c
      · by_cases he : 0 ≤ e
        · exact Or.inr (Or.inr (pivot_of_positive hz hc he))
        · exact Or.inr (Or.inl (pivot_of_negative hy (by grind) (by grind)))
      · exact Or.inl (pivot_of_negative h (by grind) (by grind))

#print axioms test3_iff

end W113.CapacityQuadratics
