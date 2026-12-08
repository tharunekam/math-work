import CubicInverseCore

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

/-- Orthogonality transforms a squared sum of character phases into the
number of collisions of their character labels, including every diagonal. -/
theorem riesz_character_collision {G I:Type*} [AddCommGroup G] [Fintype G]
    [Fintype I] (f:I→AddChar G ℂ) :
    (𝔼 x:G,conj (∑ i:I,f i x)*(∑ i:I,f i x))=
       ∑ i:I,∑ j:I,if f i=f j then (1:ℂ) else 0 := by
  classical
  have ortho (i j:I) :
      (𝔼 x:G,conj (f i x)*f j x)=if f i=f j then (1:ℂ) else 0 :=
    fourierCoeff_char (f i) (f j)
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm,ortho]
  exact Finset.sum_comm

/-- A non-degenerate respected arrangement has one unordered extra collision
and hence two extra ordered contributions to the Riesz expectation. -/
theorem single_pair_collision_count {I G:Type*} [Fintype I] [DecidableEq I]
    [DecidableEq G] (f:I→G) (a b:I) (ab:a≠b)
    (only:∀ i j,f i=f j ↔ i=j ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=a)) :
    (∑ i:I,∑ j:I,if f i=f j then (1:ℂ) else 0)=(Fintype.card I:ℂ)+2 := by
  classical
  have diff (i j:I): (if f i=f j then (1:ℂ) else 0)=
      (if i=j then 1 else 0)+
      (if i=a then (if j=b then 1 else 0) else 0)+
      (if i=b then (if j=a then 1 else 0) else 0) := by
    split_ifs <;> simp_all [only]
  have box (u v:I) : (∑ i:I,∑ j:I,if i=u then (if j=v then (1:ℂ) else 0) else 0)=1 := by
    calc
      _=∑ i:I,if i=u then (1:ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h:i=u <;> simp [h]
      _=1:=by simp
  simp_rw [diff]
  simp only [Finset.sum_add_distrib]
  rw [box a b,box b a]
  simp <;> ring

theorem no_pair_collision_count {I G:Type*} [Fintype I] [DecidableEq G]
    (f:I→G) (inj:Function.Injective f) :
    (∑ i:I,∑ j:I,if f i=f j then (1:ℂ) else 0)=(Fintype.card I:ℂ) := by
  classical
  simp only [inj.eq_iff]
  simp

/-- A positive expected surplus gives one deterministic restriction with both
many respected arrangements and small relative error. -/
theorem deterministic_purified_surplus {I:Type*} [Fintype I] [Nonempty I]
    (good bad:I→ℝ) (η τ:ℝ) (avg:τ≤𝔼 i : I, (η*good i - bad i)) :
    ∃ i,τ≤η*good i-bad i := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨m,_,maximum⟩:=Finset.exists_max_image (Finset.univ:Finset I)
    (fun i=>η*good i-bad i) Finset.univ_nonempty
  have cap:(𝔼 i : I, (η*good i - bad i))≤η*good m-bad m := by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s:=Finset.univ)
      (fun i hi=>maximum i hi)
  exact (not_lt_of_ge (avg.trans cap)) (hn m)

end E138Regularity.Higher
