import Mathlib

namespace E138Regularity.PhysicalProbeSampling

/-- Two actual parent heights determine one biaffine output for all
original marks whose row passes through both. The two anchors can lie
outside the final smaller rectangle. All output coordinates share the
same two marked heights and horizontal position. -/
theorem original_paired_height_interpolation_on {K X H I : Type*} [Field K]
    (F : X → H → I → K) (horizontal : X → K) (vertical : H → K) (marks : Set (X × H))
    (s t : H) (distinct : vertical t≠vertical s) (c₀ d₀ c₁ d₁ : I → K)
    (rows : ∀ x y, (x,y) ∈ marks → ∃ a m : I → K, ∀ i,
      F x y i=a i+vertical y*m i ∧ F x s i=a i+vertical s*m i ∧ F x t i=a i+vertical t*m i)
    (left : ∀ x y, (x,y) ∈ marks → ∀ i, F x s i=c₀ i+horizontal x*d₀ i)
    (right : ∀ x y, (x,y) ∈ marks → ∀ i, F x t i=c₁ i+horizontal x*d₁ i) :
    ∃ A B C D : I → K, ∀ x y, (x,y) ∈ marks → ∀ i,
      F x y i=A i+horizontal x*B i+vertical y*C i+(horizontal x*vertical y)*D i := by
  let C (i : I) := (c₁ i-c₀ i)/(vertical t-vertical s)
  let D (i : I) := (d₁ i-d₀ i)/(vertical t-vertical s)
  refine ⟨fun i => c₀ i-vertical s*C i,fun i => d₀ i-vertical s*D i,C,D,?_⟩
  intro x y h i
  obtain ⟨a,m,model⟩ := rows x y h
  obtain ⟨value,atS,atT⟩ := model i
  have first := atS.symm.trans (left x y h i)
  have second := atT.symm.trans (right x y h i)
  have slope : m i=((c₁ i-c₀ i)+horizontal x*(d₁ i-d₀ i))/(vertical t-vertical s) := by
    apply (eq_div_iff (sub_ne_zero.mpr distinct)).mpr
    linear_combination second-first
  have sep : m i=C i+horizontal x*D i := by
    rw [slope]
    dsimp only [C,D]
    ring
  rw [value]
  calc
    _ = (c₀ i+horizontal x*d₀ i)+(vertical y-vertical s)*m i := by linear_combination first
    _ = _ := by rw [sep]; ring

/-- Two actual parent heights determine one biaffine output for all
original marks whose row passes through both. The two anchors can lie
outside the final smaller rectangle. All output coordinates share the
same two marked heights and horizontal position. -/
theorem original_paired_height_interpolation {K X I : Type*} [Field K]
    (F : X → K → I → K) (horizontal : X → K) (marks : Set (X × K))
    (s t : K) (distinct : t≠s) (c₀ d₀ c₁ d₁ : I → K)
    (rows : ∀ x y, (x,y) ∈ marks → ∃ a m : I → K, ∀ i,
      F x y i=a i+y*m i ∧ F x s i=a i+s*m i ∧ F x t i=a i+t*m i)
    (left : ∀ x y, (x,y) ∈ marks → ∀ i, F x s i=c₀ i+horizontal x*d₀ i)
    (right : ∀ x y, (x,y) ∈ marks → ∀ i, F x t i=c₁ i+horizontal x*d₁ i) :
    ∃ A B C D : I → K, ∀ x y, (x,y) ∈ marks → ∀ i,
      F x y i=A i+horizontal x*B i+y*C i+(horizontal x*y)*D i := by

  exact original_paired_height_interpolation_on F horizontal id marks s t distinct c₀ d₀ c₁ d₁ rows left right

end E138Regularity.PhysicalProbeSampling
