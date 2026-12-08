import NestedSignedIntegerClips

namespace E138Regularity.Straightening
open Finset Classical

/-- For one residue and short terminal block, one choice of the signed
terminal lift and the two ancestor lifts, the original source is sampled
on a single contiguous parameter interval or nowhere. The cut includes
the original terminal-index bound and both zero-extension cutoffs. -/
theorem signed_three_level_cell {W L K₂ K₁ M : ℕ}
    (v r b : ℕ) (x d t₂ q₂ t₁ q₁ n₂ p₂ n₁ p₁ n₀ p₀ : ℤ) :
    let y (j : ℕ) := x+(j:ℤ)*d-n₂*p₂
    let z (j : ℕ) := t₂+q₂*y j-n₁*p₁
    let w (j : ℕ) := t₁+q₁*z j-n₀*p₀
    let S := (range W).filter (fun j : ℕ => v+r*(j+W*b)<L ∧
      0≤y j ∧ y j<K₂ ∧ 0≤z j ∧ z j<K₁ ∧ 1≤w j ∧ w j≤M)
    S=∅ ∨ ∃ u k : ℕ, u≤k ∧ k<W ∧ S=Icc u k ∧
      ∀ j ∈ S, w j=w u+((j:ℤ)-(u:ℤ))*(q₁*q₂*d) := by
  intro y z w S
  let b₂ := x-n₂*p₂
  let b₁ := t₂+q₂*b₂-n₁*p₁
  let b₀ := t₁+q₁*b₁-n₀*p₀
  let offset : Fin 4 → ℤ := ![(v:ℤ)+(r:ℤ)*((W:ℤ)*(b:ℤ)),b₂,b₁,b₀]
  let slope : Fin 4 → ℤ := ![(r:ℤ),d,q₂*d,q₁*q₂*d]
  let low : Fin 4 → ℤ := ![0,0,0,1]
  let hi : Fin 4 → ℤ := ![(L:ℤ)-1,(K₂:ℤ)-1,(K₁:ℤ)-1,(M:ℤ)]
  have A (j : ℕ) : y j=b₂+(j:ℤ)*d ∧ z j=b₁+(j:ℤ)*(q₂*d) ∧ w j=b₀+(j:ℤ)*(q₁*q₂*d) :=
    three_original_signed_coordinates x d t₂ q₂ t₁ q₁ n₂ p₂ n₁ p₁ n₀ p₀ j
  have I (j : ℕ) : ((v+r*(j+W*b):ℕ):ℤ)=(v:ℤ)+(r:ℤ)*((W:ℤ)*(b:ℤ))+(j:ℤ)*(r:ℤ) := by
    push_cast
    ring
  let T := (range W).filter (fun j : ℕ => ∀ i, low i≤offset i+(j:ℤ)*slope i ∧ offset i+(j:ℤ)*slope i≤hi i)
  have same : S=T := by
    ext j
    simp only [S,T,mem_filter]
    apply and_congr_right
    intro _
    have nonneg : 0≤((v+r*(j+W*b):ℕ):ℤ) := by positivity
    rw [I j] at nonneg
    have bounds : v+r*(j+W*b)<L ↔ (v:ℤ)+(r:ℤ)*((W:ℤ)*(b:ℤ))+(j:ℤ)*(r:ℤ)≤(L:ℤ)-1 := by
      rw [←I j]
      omega
    rw [bounds,(A j).1,(A j).2.1,(A j).2.2]
    simp [Fin.forall_fin_succ, low,hi,offset,slope]
    omega
  rcases simultaneous_integer_affine_clips W offset slope low hi with empty|⟨u,k,ord,fit,part⟩
  · exact Or.inl (same.trans empty)
  · refine Or.inr ⟨u,k,ord,fit,same.trans part,?_⟩
    intro j _
    rw [(A j).2.2,(A u).2.2]
    ring

end E138Regularity.Straightening
