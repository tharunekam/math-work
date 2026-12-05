prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.RCases
import Init.Grind.Lemmas

namespace MathFleet.W104.ProjectiveRoots
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

omit [IsCharP K 2] in
private theorem nz_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  rcases Field.of_mul_eq_zero h with e | e
  · exact hx e
  · exact hy e

omit [IsCharP K 2] in
private theorem cancel_factor {x y a : K} (ha : a ≠ 0) (h : x*a=y*a) : x=y := by
  have hp : (x-y)*a=0 := by grind
  rcases Field.of_mul_eq_zero hp with e | e
  · grind
  · exact (ha e).elim

/-- Representatives of the lines in the fixed-field plane spanned by 1,u. -/
def vector (sigma : K → K) (u : K) : Option {z : K // sigma z=z} → K
  | none => 1
  | some z => u+z.val

private theorem vector_nonzero (sigma : K → K)
    {u : K} (hu : sigma u ≠ u) (i : Option {z : K // sigma z=z}) :
    vector sigma u i ≠ 0 := by
  cases i with
  | none =>
    exact fun e => Field.zero_ne_one e.symm
  | some z =>
    intro hz
    change u+z.val=0 at hz
    have he : u=z.val := by grind
    exact hu (by rw [he,z.property])

private theorem line_separation (sigma : K → K)
    (hadd : ∀ x y, sigma (x+y)=sigma x+sigma y) (hone : sigma 1=1)
    {u : K} (hu : sigma u ≠ u) (i j : Option {z : K // sigma z=z})
    (h : sigma (vector sigma u i)*vector sigma u j =
      sigma (vector sigma u j)*vector sigma u i) : i=j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some z =>
      simp only [vector,hadd,hone,z.property] at h
      exact (hu (by grind)).elim
  | some z =>
    cases j with
    | none =>
      simp only [vector,hadd,hone,z.property] at h
      exact (hu (by grind)).elim
    | some y =>
      simp only [vector,hadd,z.property,y.property] at h
      have hp : (sigma u-u)*(z.val-y.val)=0 := by grind
      rcases Field.of_mul_eq_zero hp with he | he
      · exact (hu (by grind)).elim
      · apply congrArg some
        apply Subtype.ext
        grind

/-- Every projective line gives a root of the same nonzero shifted
    Frobenius product. This explicitly injects the fixed field plus one
    additional point into that root fiber. In a finite field of order
    2^m with sigma=Frob^k its domain has 2^gcd(k,m)+1 elements. -/
theorem large_projected_fiber (sigma : K → K)
    (hadd : ∀ x y, sigma (x+y)=sigma x+sigma y)
    (hmul : ∀ x y, sigma (x*y)=sigma x*sigma y)
    (h0 : sigma 0=0) (h1 : sigma 1=1)
    (hinj : ∀ {x y}, sigma x=sigma y → x=y)
    (hsurj : ∀ y, ∃ x, sigma x=y)
    {u : K} (hu : sigma (sigma u) ≠ u) :
    ∃ t : K, t ≠ 0 ∧
      ∃ F : Option {z : K // sigma z=z} → K,
        (∀ i j, F i=F j → i=j) ∧ (∀ i, F i*sigma (F i)+F i=t) := by
  have hsu : sigma u ≠ u := by intro e; exact hu (by rw [e,e])
  have hden : sigma u+u ≠ 0 := by intro e; exact hsu (by grind)
  let a := (sigma (sigma u)+u)/(sigma u+u)
  have ha : a*(sigma u+u)=sigma (sigma u)+u := Field.div_mul_cancel hden
  have ha0 : a ≠ 0 := by intro e; rw [e] at ha; exact hu (by grind)
  have hb0 : a+1 ≠ 0 := by
    intro e
    have hA : a=1 := by grind
    rw [hA] at ha
    have hconj : sigma (sigma u)=sigma u := by grind
    exact hsu (hinj hconj)
  obtain ⟨c,hc⟩ := hsurj a
  have hc0 : c ≠ 0 := by intro e; rw [e,h0] at hc; exact ha0 hc.symm
  let t := (a+1)/(c*a)
  have ht : t*(c*a)=a+1 := Field.div_mul_cancel (nz_mul hc0 ha0)
  have ht0 : t ≠ 0 := by intro e; rw [e] at ht; exact hb0 (by grind)
  let V := vector sigma u
  let F := fun i : Option {z : K // sigma z=z} => (sigma (V i)/(V i))/c
  have hn (i) : V i ≠ 0 := vector_nonzero sigma hsu i
  have hF (i) : F i*c*(V i)=sigma (V i) := by
    dsimp only [F]
    rw [Field.div_mul_cancel hc0,Field.div_mul_cancel (hn i)]
  have hL (i) : sigma (sigma (V i))+a*sigma (V i)+(a+1)*(V i)=0 := by
    cases i with
    | none => simp only [V,vector,h1]; grind
    | some z => simp only [V,vector,hadd,z.property]; grind
  refine ⟨t,ht0,F,?_,?_⟩
  · intro i j he
    apply line_separation sigma hadd h1 hsu i j
    change sigma (V i)*V j=sigma (V j)*V i
    calc
      sigma (V i)*V j = (F i*c*V i)*V j := by rw [hF i]
      _ = (F j*c*V j)*V i := by rw [he]; grind
      _ = sigma (V j)*V i := by rw [hF j]
  · intro i
    have hs := congrArg sigma (hF i)
    simp only [hmul,hc] at hs
    apply cancel_factor (nz_mul (nz_mul hc0 ha0) (hn i))
    calc
      (F i*sigma (F i)+F i)*(c*a*V i) =
        sigma (F i)*a*(F i*c*V i)+a*(F i*c*V i) := by grind
      _ = (a+1)*V i := by rw [hF i,hs]; have hr := hL i; grind
      _ = t*(c*a*V i) := by
        calc
          (a+1)*V i = (t*(c*a))*V i := by rw [ht]
          _ = _ := by grind

#print axioms large_projected_fiber
end MathFleet.W104.ProjectiveRoots
