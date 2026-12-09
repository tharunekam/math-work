import Mathlib

open Set
open scoped Classical BigOperators

namespace W57.MultiblockGeneric

/-- The difference map for two different unordered edges of a forest is onto. -/
theorem independent_differences {ι R : Type*} [AddCommGroup R] {a b c d : ι}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) (u v : R) :
    ∃ f : ι → R, f a-f b = u ∧ f c-f d = v := by
  classical
  let f (i : ι) := if i=a then u else 0
  have hbase : f a-f b = u := by simp [f,hab.symm]
  by_cases h : c=a ∨ c=b
  · have hd : d ≠ a ∧ d ≠ b := by
      constructor <;> intro he <;> rcases h with h | h
      · exact hcd (h.trans he.symm)
      · exact hne (Or.inr ⟨he.symm,h.symm⟩)
      · exact hne (Or.inl ⟨h.symm,he.symm⟩)
      · exact hcd (h.trans he.symm)
    refine ⟨fun i => if i=d then f c-v else f i,?_,?_⟩
    · simpa [hd.1.symm,hd.2.symm] using hbase
    · simp [hcd]
  · have hc : c ≠ a ∧ c ≠ b := not_or.mp h
    refine ⟨fun i => if i=c then v+f d else f i,?_,?_⟩
    · simpa [hc.1.symm,hc.2.symm] using hbase
    · simp [hcd.symm]

/-- The resultant of two quadratics, including evaluations where an input
temporarily drops in degree. -/
def res {R : Type*} [CommRing R] (A B C E F G : R) :=
  (A*G-E*C)^2 - (A*F-E*B)*(B*G-F*C)

theorem res_zero_of_common_root {A B C E F G t : ℝ}
    (h : A*t^2+B*t+C=0) (k : E*t^2+F*t+G=0) : res A B C E F G = 0 := by
  have h1 : (A*F-E*B)*t+(A*G-E*C)=0 := by linear_combination A*k-E*h
  have h2 : -(A*F-E*B)*t^2+(B*G-F*C)=0 := by linear_combination B*k-F*h
  unfold res
  linear_combination ((A*G-E*C)-(A*F-E*B)*t)*h1 - (A*F-E*B)*h2

abbrev Poly (ι : Type*) := MvPolynomial (ι × Fin 2) ℝ

noncomputable def diffP {ι : Type*} (a b : ι) (k : Fin 2) : Poly ι :=
  MvPolynomial.X (a,k)-MvPolynomial.X (b,k)

noncomputable def coefA {ι : Type*} (a b : ι) : Poly ι :=
  diffP a b 0 ^ 2 + diffP a b 1 ^ 2

noncomputable def coefB {ι : Type*} (a b : ι) (c : ℂ) : Poly ι :=
  -2*(diffP a b 0 * MvPolynomial.C c.re + diffP a b 1 * MvPolynomial.C c.im)

noncomputable def coefC {ι : Type*} (c : ℂ) : Poly ι :=
  MvPolynomial.C (Complex.normSq c-1)

noncomputable def contactPolynomial {ι : Type*} (i j k l : ι) (c d : ℂ) : Poly ι :=
  res (coefA i j) (coefB i j c) (coefC c) (coefA k l) (coefB k l d) (coefC d)

/-- A choice of real velocity zero on the first edge and one on the second
witnesses that the simultaneous-contact polynomial is nonzero. -/
theorem contactPolynomial_ne_zero {ι : Type*} {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ¬ ((i=k ∧ j=l) ∨ (i=l ∧ j=k))) (c d : ℂ) (hc : 1 < ‖c‖) :
    contactPolynomial i j k l c d ≠ 0 := by
  obtain ⟨f,hf,hg⟩ := independent_differences hij hkl hne (0:ℝ) 1
  let x (p : ι × Fin 2) := if p.2=0 then f p.1 else 0
  have hn : Complex.normSq c-1 ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [hc,sq_nonneg (‖c‖-1)]
  intro he
  have h := congrArg (fun p : Poly ι => MvPolynomial.eval x p) he
  simp [contactPolynomial,res,coefA,coefB,coefC,diffP,x,hf,hg,hn] at h
  exact hn (by linarith only [h])

/-- Distinct centers with the same moving block pair also supply a nonzero
resultant, by choosing the relative velocity parallel or perpendicular to their
center difference according as their constant terms agree or differ. -/
theorem same_pair_ne_zero {ι : Type*} {i j : ι} (hij : i ≠ j) {c d : ℂ}
    (hcd : c ≠ d) (hc : 1 < ‖c‖) : contactPolynomial i j i j c d ≠ 0 := by
  classical
  let a := c.re-d.re
  let b := c.im-d.im
  have hpos : 0 < a^2+b^2 := by
    by_contra! hh
    have h1 : a=0 := by nlinarith only [hh,sq_nonneg b,sq_nonneg a]
    have h2 : b=0 := by nlinarith only [hh,sq_nonneg b,sq_nonneg a]
    exact hcd (Complex.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
  have hc0 : 0 < Complex.normSq c-1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith only [hc,sq_nonneg (‖c‖-1)]
  have pick (x y : ℝ) (hres :
      res (x^2+y^2) (-2*(x*c.re+y*c.im)) (Complex.normSq c-1)
          (x^2+y^2) (-2*(x*d.re+y*d.im)) (Complex.normSq d-1) ≠ 0) :
      contactPolynomial i j i j c d ≠ 0 := by
    let f (p : ι × Fin 2) : ℝ := if p.1=i then (if p.2=0 then x else y) else 0
    intro he
    have h := congrArg (fun p : Poly ι => MvPolynomial.eval f p) he
    apply hres
    simpa [contactPolynomial,res,coefA,coefB,coefC,diffP,f,hij.symm] using h
  by_cases he : Complex.normSq c = Complex.normSq d
  · apply pick a b
    have hid : res (a^2+b^2) (-2*(a*c.re+b*c.im)) (Complex.normSq c-1)
        (a^2+b^2) (-2*(a*d.re+b*d.im)) (Complex.normSq d-1) =
        (a^2+b^2)*(Complex.normSq c-1)*(-2*(a^2+b^2))^2 := by
      rw [← he]; unfold res; dsimp only [a,b]; ring
    rw [hid]
    exact mul_ne_zero (mul_ne_zero hpos.ne' hc0.ne') (pow_ne_zero _ (mul_ne_zero (by norm_num) hpos.ne'))
  · apply pick (-b) a
    have hid : res ((-b)^2+a^2) (-2*((-b)*c.re+a*c.im)) (Complex.normSq c-1)
        ((-b)^2+a^2) (-2*((-b)*d.re+a*d.im)) (Complex.normSq d-1) =
        ((a^2+b^2)*(Complex.normSq d-Complex.normSq c))^2 := by
      unfold res; dsimp only [a,b]; ring
    rw [hid]
    exact pow_ne_zero _ (mul_ne_zero hpos.ne' (sub_ne_zero.mpr (Ne.symm he)))

#print axioms same_pair_ne_zero

noncomputable def velocity {ι : Type*} (x : ι × Fin 2 → ℝ) (i j : ι) : ℂ :=
  ⟨x (i,0)-x (j,0), x (i,1)-x (j,1)⟩

private theorem circle_row {u c : ℂ} {s : ℝ} (h : dist (s • u) c = 1) :
    (u.re^2+u.im^2)*s^2+(-2*(u.re*c.re+u.im*c.im))*s+(Complex.normSq c-1)=0 := by
  have he : dist (s • u) c ^ 2 = 1 := by rw [h,one_pow]
  rw [Complex.dist_eq_re_im,Real.sq_sqrt (by positivity)] at he
  simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero] at he
  rw [Complex.normSq_apply]
  nlinarith only [he]

set_option maxHeartbeats 1800000 in
theorem eval_zero_of_simultaneous {ι : Type*} (x : ι × Fin 2 → ℝ) {i j k l : ι}
    {c d : ℂ} {s : ℝ} (hc : dist (s • velocity x i j) c = 1)
    (hd : dist (s • velocity x k l) d = 1) :
    MvPolynomial.eval x (contactPolynomial i j k l c d) = 0 := by
  simp only [contactPolynomial,res,coefA,coefB,coefC,diffP,map_sub,map_add,map_mul,map_pow,
    map_neg,map_ofNat,MvPolynomial.eval_X,MvPolynomial.eval_C]
  exact res_zero_of_common_root (circle_row hc) (circle_row hd)

/-- One can avoid a finite list of nonzero polynomials inside *any* box with
infinite real coordinate sets, in particular inside every nonempty open box. -/
theorem avoid_in_box {σ I : Type*} (F : Finset I) (p : I → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ F, p i ≠ 0) (s : σ → Set ℝ) (hs : ∀ i, (s i).Infinite) :
    ∃ x ∈ Set.univ.pi s, ∀ i ∈ F, MvPolynomial.eval x (p i) ≠ 0 := by
  classical
  let Q := ∏ i ∈ F, p i
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  by_contra! nowhere
  apply hQ
  apply MvPolynomial.funext_set s hs
  intro x hx
  obtain ⟨i,hi,hzero⟩ := nowhere x hx
  change MvPolynomial.eval x (∏ j ∈ F, p j) = _
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero hi hzero

/-- Within any open coordinate box, select all block velocities at once so every
specified pair of contacts on different unordered block pairs has different times. -/
theorem avoid_simultaneous_in_box {ι I : Type*} (F : Finset I)
    (i j k l : I → ι) (c d : I → ℂ)
    (hgood : ∀ e ∈ F, i e ≠ j e ∧ k e ≠ l e ∧
      ¬ ((i e=k e ∧ j e=l e) ∨ (i e=l e ∧ j e=k e)) ∧ 1 < ‖c e‖)
    (B : ι × Fin 2 → Set ℝ) (hB : ∀ n, (B n).Infinite) :
    ∃ x ∈ Set.univ.pi B, ∀ e ∈ F, ∀ s : ℝ,
      dist (s • velocity x (i e) (j e)) (c e) = 1 →
      dist (s • velocity x (k e) (l e)) (d e) ≠ 1 := by
  let p (e : I) := contactPolynomial (i e) (j e) (k e) (l e) (c e) (d e)
  have hp (e) (he : e ∈ F) : p e ≠ 0 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hgood e he
    exact contactPolynomial_ne_zero h₁ h₂ h₃ (c e) (d e) h₄
  obtain ⟨x,hx,hp'⟩ := avoid_in_box F p hp B hB
  exact ⟨x,hx,fun e he _ hc hd => hp' e he (eval_zero_of_simultaneous x hc hd)⟩

/-- After orienting each unordered block pair consistently, all simultaneous
unit contacts can be confined to a single block pair with a single center. -/
theorem avoid_all_distinct_constraints {ι I : Type*} (F : Finset I)
    (i j k l : I → ι) (c d : I → ℂ)
    (hgood : ∀ e ∈ F, i e ≠ j e ∧ k e ≠ l e ∧ 1 < ‖c e‖ ∧
      (¬ ((i e=k e ∧ j e=l e) ∨ (i e=l e ∧ j e=k e)) ∨
        (i e=k e ∧ j e=l e ∧ c e ≠ d e)))
    (B : ι × Fin 2 → Set ℝ) (hB : ∀ n, (B n).Infinite) :
    ∃ x ∈ Set.univ.pi B, ∀ e ∈ F, ∀ s : ℝ,
      dist (s • velocity x (i e) (j e)) (c e) = 1 →
      dist (s • velocity x (k e) (l e)) (d e) ≠ 1 := by
  let p (e : I) := contactPolynomial (i e) (j e) (k e) (l e) (c e) (d e)
  have hp (e) (he : e ∈ F) : p e ≠ 0 := by
    obtain ⟨h₁,h₂,hc,h⟩ := hgood e he
    rcases h with hn | ⟨hik,hjl,hd⟩
    · exact contactPolynomial_ne_zero h₁ h₂ hn (c e) (d e) hc
    · dsimp only [p]
      rw [← hik,← hjl]
      exact same_pair_ne_zero h₁ hd hc
  obtain ⟨x,hx,hp'⟩ := avoid_in_box F p hp B hB
  exact ⟨x,hx,fun e he _ hc hd => hp' e he (eval_zero_of_simultaneous x hc hd)⟩

#print axioms avoid_all_distinct_constraints

#print axioms avoid_simultaneous_in_box

#print axioms independent_differences
#print axioms contactPolynomial_ne_zero
#print axioms eval_zero_of_simultaneous
#print axioms avoid_in_box

end W57.MultiblockGeneric
