import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Erdos132.CircleChordProgressions

/-- Squared Euclidean length in complex coordinates. -/
def sq (z : ℂ) : ℝ := z.re^2+z.im^2
private def bar (z : ℂ) : ℂ := ⟨z.re,-z.im⟩

private theorem product_bar (z : ℂ) : z*bar z=(sq z : ℂ) := by
  apply Complex.ext <;> simp [bar,sq,Complex.mul_re,Complex.mul_im,pow_two] <;> ring

private theorem chord_identity (a b : ℂ) :
    (sq (a-b) : ℂ)=a*bar a+b*bar b-(a*bar b+bar a*b) := by
  apply Complex.ext <;> simp [bar,sq,Complex.mul_re,Complex.mul_im,pow_two] <;> ring

theorem sq_mul (a b : ℂ) : sq (a*b)=sq a*sq b := by
  simp only [sq,Complex.mul_re,Complex.mul_im]
  ring

theorem sq_pos {a : ℂ} (different : a≠0) : 0<sq a := by
  by_contra! small
  unfold sq at small
  have h (x : ℝ) (sqx : x^2=0) : x=0 := by
    rcases mul_eq_zero.mp (show x*x=0 by simpa only [pow_two] using sqx) with z|z <;> exact z
  apply different
  apply Complex.ext
  · exact h a.re (by linarith [sq_nonneg a.re,sq_nonneg a.im])
  · exact h a.im (by linarith [sq_nonneg a.re,sq_nonneg a.im])

/-- Equal consecutive chords on a circle and distinct endpoints leave only
the forward rotation. This identity also rules out switching orientation
on a densely occupied circular vertex path. -/
theorem consecutive {a b c : ℂ} (middle : b≠0) (ends : a≠c)
    (ra : sq a=sq b) (rc : sq c=sq b) (chords : sq (a-b)=sq (c-b)) :
    a*c=b^2 := by
  have aRad : a*bar a=b*bar b := by rw [product_bar,product_bar,ra]
  have cRad : c*bar c=b*bar b := by rw [product_bar,product_bar,rc]
  have equal := congrArg (fun q : ℝ => (q:ℂ)) chords
  change (sq (a-b):ℂ)=(sq (c-b):ℂ) at equal
  rw [chord_identity,chord_identity] at equal
  have orth : (a-c)*bar b+(bar a-bar c)*b=0 := by
    linear_combination aRad-cRad-equal
  have product : ((a-c)*(a*c-b^2))*bar b=0 := by
    linear_combination a*c*orth-c*b*aRad+a*b*cRad
  have nonzero : bar b≠0 := by
    intro z
    apply middle
    apply Complex.ext
    · have real := congrArg Complex.re z
      change b.re = 0 at real
      exact real
    · have imag := congrArg Complex.im z
      change -b.im = 0 at imag
      change b.im = 0
      linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp product).resolve_right nonzero)).resolve_left (sub_ne_zero.mpr ends))

theorem unit_chord {a c : ℂ} (ra : sq a=1) (rc : sq c=1)
    (chord : sq (a-1)=sq (c-1)) : a=c ∨ a*c=1 := by
  by_cases equal : a=c
  · exact Or.inl equal
  · apply Or.inr
    have unit : sq (1:ℂ)=1 := by norm_num [sq]
    simpa only [one_pow] using consecutive (b:=1) one_ne_zero equal
      (ra.trans unit.symm) (rc.trans unit.symm) chord

/-- A chain of equiradial positions with the adjacent product relation is a
geometric progression. Index zero, the ratio, and the length are explicit. -/
theorem segment (z : ℕ→ℂ) (top : ℕ) (nonzero : ∀ i≤top, z i≠0)
    (triples : ∀ i, i+2≤top → z i*z (i+2)=(z (i+1))^2) :
    ∀ i≤top, z i=z 0*(z 1/z 0)^i := by
  let u := z 1/z 0
  have first : z 1=z 0*u := by
    dsimp [u]
    field_simp [nonzero 0 (Nat.zero_le _)]
  have step (i : ℕ) (within : i+1≤top) : z (i+1)=z i*u := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have previous := ih (by omega)
      apply mul_left_cancel₀ (nonzero i (by omega))
      calc
        z i*z ((i+1)+1)=(z (i+1))^2 := triples i (by omega)
        _=z (i+1)*(z i*u) := by rw [←previous,pow_two]
        _=z i*(z (i+1)*u) := by ring
  intro i bound
  induction i with
  | zero => simp
  | succ i ih =>
    rw [step i (by omega),ih (by omega),pow_succ]
    dsimp [u]
    ring

/-- Closure of an injective full circle path forces a primitive period in
the elementary form of a returning nth power and no earlier return. -/
theorem full_period {z : ℕ→ℂ} {n : ℕ} (positive : 0<n) (u : ℂ)
    (z0 : z 0≠0) (form : ∀ i≤n,z i=z 0*u^i) (closed : z n=z 0)
    (separate : ∀ i, 0 < i → i < n → z i≠z 0) :
    u^n=1 ∧ ∀ i, 0 < i → i < n → u^i≠1 := by
  constructor
  · apply mul_left_cancel₀ z0
    rw [←form n (Nat.le_refl n),closed,mul_one]
  · intro i pos lt back
    apply separate i pos lt
    rw [form i lt.le,back,mul_one]

/-- Twelve consecutive occupied vertices, with their eleventh chord equal
to their second, determine a primitive thirteenth-root rotation. -/
theorem punctured_thirteen {u : ℂ}
    (unit11 : sq (u^11)=1) (unit2 : sq (u^2)=1)
    (chord : sq (u^11-1)=sq (u^2-1)) (nonzero : u≠0) (notNine : u^9≠1) :
    u^13=1 ∧ u≠1 := by
  have power : u^13=1 := by
    rcases unit_chord unit11 unit2 chord with same|inverse
    · exfalso
      apply notNine
      apply mul_right_cancel₀ (pow_ne_zero 2 nonzero)
      rw [one_mul,←pow_add]
      exact same
    · simpa only [←pow_add] using inverse
  refine ⟨power,?_⟩
  intro trivial
  apply notNine
  simp [trivial]

end Erdos132.CircleChordProgressions
#print axioms Erdos132.CircleChordProgressions.consecutive
#print axioms Erdos132.CircleChordProgressions.segment
#print axioms Erdos132.CircleChordProgressions.full_period
#print axioms Erdos132.CircleChordProgressions.punctured_thirteen
