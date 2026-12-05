import CoverAssembly
import OddCofaceCount

/-! Realizing a diagonal integral section on unused ridges by their actual private cofaces. -/
namespace W112.PrivateCover

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverProjection

variable {m n p : ℕ}

/-- Giving each unused ridge a private physical top coface gives unique integral
coefficients on all cover coordinates, including when the family is empty. -/
theorem diagonal_sections {X R : Family m} (degree : ∀ r ∈ R, r.card=n)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (privateFace : ∀ r ∈ R, ∃ v : Fin m, v ∉ r ∧
      ∀ s ∈ R, s ⊆ insert v r → s=r) :
    ∃ U : Family m,
      (∀ t ∈ U, t.card=n+1 ∧ t ∉ X ∧ ∃ r ∈ R, r ⊆ t) ∧
      ∀ z : Face m → ℤ, ∃! h : Face m → ℤ, Supported U h ∧ ∀ r ∈ R, bd h r=z r := by
  classical
  let v (r : ↥R) := (privateFace r.1 r.2).choose
  let tau (r : ↥R) : Face m := insert (v r) r.1
  have off (r : ↥R) : v r ∉ r.1 := (privateFace r.1 r.2).choose_spec.1
  have only (r : ↥R) (s : Face m) (hs : s ∈ R) (sub : s ⊆ tau r) : s=r.1 :=
    (privateFace r.1 r.2).choose_spec.2 s hs sub
  have own (r : ↥R) : r.1 ⊆ tau r := Finset.subset_insert _ _
  have inj : Function.Injective tau := by
    intro i j eq
    apply Subtype.ext
    exact only j i.1 i.2 (by rw [←eq]; exact own i)
  let U := Finset.univ.image tau
  have member (r : ↥R) : tau r ∈ U := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  have value (u : Face m → ℤ) (su : Supported U u) (r : ↥R) :
      bd u r.1 = sgn (tau r) (v r) * u (tau r) := by
    unfold bd
    apply Finset.sum_eq_single (v r)
    · intro y hy different
      have outside : insert y r.1 ∉ U := by
        intro mem
        obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mem
        have jr : j = r := Subtype.ext (only j r.1 r.2 (by rw [eq]; exact Finset.subset_insert _ _)).symm
        subst j
        have inn : y ∈ tau r := by rw [eq]; exact Finset.mem_insert_self _ _
        exact different ((Finset.mem_insert.mp inn).resolve_right (Finset.mem_sdiff.mp hy).2)
      rw [su _ outside,mul_zero]
    · intro no
      exact (no (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,off r⟩)).elim
  refine ⟨U,?_,?_⟩
  · intro t ht
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨by change (insert (v r) r.1).card=n+1; rw [Finset.card_insert_of_notMem (off r),degree r.1 r.2],
      unused r.1 r.2 (v r) (off r),r.1,r.2,own r⟩
  · intro z
    let h (t : Face m) : ℤ := ∑ r : ↥R, if tau r=t then sgn t (v r) * z r.1 else 0
    have sh : Supported U h := by
      intro t ht
      apply Finset.sum_eq_zero
      intro r _
      have ne : tau r ≠ t := fun eq => ht (eq ▸ member r)
      simp [ne]
    have atTop (r : ↥R) : h (tau r)=sgn (tau r) (v r) * z r.1 := by
      unfold h
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ ne
        simp [show tau j ≠ tau r from fun eq => ne (inj eq)]
      · simp
    refine ⟨h,⟨sh,?_⟩,?_⟩
    · intro r hr
      let i : ↥R := ⟨r,hr⟩
      rw [show bd h r = sgn (tau i) (v i) * h (tau i) from value h sh i,atTop,←mul_assoc,sgn_square,one_mul]
    · rintro u ⟨su,coordinates⟩
      funext t
      by_cases ht : t ∈ U
      · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ht
        have eq := coordinates r.1 r.2
        rw [value u su r] at eq
        rw [atTop,←eq,←mul_assoc,sgn_square,one_mul]
      · rw [su t ht,sh t ht]

/-- A small family has the required section by the combinatorial private-coface
theorem. Only the stated integral filling degree of the avoidance complex is needed. -/
theorem extend_of_small_cover_filling {X R : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+2)) (acX : Acyclic X)
    (degree : ∀ r ∈ R, r.card=p+2) (budget : R.card ≤ m-(p+2))
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R (p+2))
    (fills : ∀ z : Face m → ℤ, Grade (p+2) z → (∀ s, bd z s = 0) →
      (∀ r ∈ R, z r = 0) → ∃ f : Face m → ℤ, Supported (candidates R (p+2)) f ∧
        ∀ s, bd f s = z s) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=p+2 → s ∈ Y := by
  obtain ⟨U,tops,sec⟩ := diagonal_sections degree unused
    (fun _ hr => W112.BoundaryCut.exists_private_coface R degree budget hr)
  exact W112.CoverAssembly.extend_of_cover_sections hX dimX acX unused cover sec tops fills

end W112.PrivateCover
