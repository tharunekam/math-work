import CoverProjection
import SelectFacets

/-! Selecting actual top faces from an integral quotient section on a covering family. -/
namespace W112.CoverAssembly

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverChains
open W112.CoverProjection W112.SelectFacets

variable {m p : ℕ}

private theorem boundary_grade {q : ℕ} {f : Face m → ℤ} (hf : Grade (q+1) f) : Grade q (bd f) := by
  intro s hs
  have ex : ∃ v ∈ Finset.univ \ s, f (insert v s) ≠ 0 := by
    by_contra! no
    apply hs
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    rw [no v hv,mul_zero]
  obtain ⟨v,hv,nz⟩ := ex
  have size := hf _ nz
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at size
  omega

private theorem bd_sum (u w : Face m → ℤ) (r : Face m) :
    bd (fun t => u t + w t) r = bd u r + bd w r := by
  simpa using bd_add_mul u w 1 r

/-- Actual top simplices U supply unique integral coordinates on R. The avoidance
complex needs only integral fillings in the ridge degree. -/
theorem extend_of_cover_sections {X R U : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+2)) (acX : Acyclic X)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R (p+2))
    (sections : ∀ z : Face m → ℤ, ∃! h : Face m → ℤ,
      Supported U h ∧ ∀ r ∈ R, bd h r = z r)
    (tops : ∀ t ∈ U, t.card=p+3 ∧ t ∉ X ∧ ∃ r ∈ R, r ⊆ t)
    (fills : ∀ z : Face m → ℤ, Grade (p+2) z → (∀ s, bd z s = 0) →
      (∀ r ∈ R, z r = 0) → ∃ f : Face m → ℤ, Supported (candidates R (p+2)) f ∧
        ∀ s, bd f s = z s) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=p+2 → s ∈ Y := by
  classical
  apply (extension_iff_selected_columns hX dimX acX).2
  obtain ⟨J,hJ,fresh,coords⟩ := choose_avoiding_columns (by omega : 0<p+2) hX cover
  have kinds {t : Face m} (ht : t ∈ J) : t.card = p+3 ∧ avoids R t :=
    (Finset.mem_filter.mp (hJ ht)).2
  have apart {t : Face m} (hj : t ∈ J) (hu : t ∈ U) : False := by
    obtain ⟨r,hr,rt⟩ := (tops t hu).2.2
    exact (kinds hj).2 r hr rt
  refine ⟨J ∪ U,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with j | u
    · exact ⟨(kinds j).1,fresh t j⟩
    · exact ⟨(tops t u).1,(tops t u).2.1⟩
  · intro z gz cz
    obtain ⟨h,⟨sh,sectionR⟩,hUnique⟩ := sections z
    have gh : Grade (p+3) h := by
      intro t ht
      by_contra ne
      exact ht (sh t (fun hu => ne (tops t hu).1))
    let d : Face m → ℤ := fun t => z t + (-1) * bd h t
    have gd : Grade (p+2) d := by
      intro t ht
      by_cases e : z t = 0
      · apply boundary_grade gh
        intro b
        exact ht (by simp [d,e,b])
      · exact gz t e
    have cd (t : Face m) : bd d t = 0 := by
      change bd (fun s => z s + (-1) * bd h s) t = 0
      rw [bd_add_mul,cz,bd_bd]
      ring
    have vanish (r : Face m) (hr : r ∈ R) : d r = 0 := by
      change z r + (-1) * bd h r = 0
      rw [sectionR r hr]
      ring
    obtain ⟨f,sf,fill⟩ := fills d gd cd vanish
    obtain ⟨w,⟨sw,rep⟩,unique⟩ := coords f sf
    refine ⟨fun t => h t + w t,⟨?_,?_⟩,?_⟩
    · intro t nz
      by_cases hu : t ∈ U
      · exact ⟨Finset.mem_union_right _ hu,(tops t hu).1⟩
      · have hj : t ∈ J := by
          by_contra no
          exact nz (by
            change h t + w t = 0
            rw [sh t hu,sw t no,add_zero])
        exact ⟨Finset.mem_union_left _ hj,(kinds hj).1⟩
    · intro s hs
      rw [bd_sum,rep s hs,fill]
      change bd h s + (z s + (-1) * bd h s) = z s
      ring
    · rintro u ⟨chain,same⟩
      let j := mask J u
      let b := mask U u
      have sj : Supported J j := fun t ht => by simp [j,mask,ht]
      have sb : Supported U b := fun t ht => by simp [b,mask,ht]
      have parts : u = fun t => b t + j t := by
        funext t
        by_cases hj : t ∈ J
        · have hu : t ∉ U := apart hj
          simp [b,j,mask,hj,hu]
        · by_cases hu : t ∈ U
          · simp [b,j,mask,hj,hu]
          · have zero : u t = 0 := by
              by_contra nz
              exact (Finset.mem_union.mp (chain t nz).1).elim hj hu
            simp [b,j,mask,hj,hu,zero]
      have eb : b = h := by
        apply hUnique b
        refine ⟨sb,?_⟩
        intro r hr
        have zero : bd j r = 0 := by
          unfold bd
          apply Finset.sum_eq_zero
          intro v _
          have outside : insert v r ∉ J := fun hj => (kinds hj).2 r hr (Finset.subset_insert _ _)
          rw [sj _ outside,mul_zero]
        have gb : Grade (p+2) (bd u) := boundary_grade (fun t ht => (chain t ht).2)
        have eq := unused_coordinate_unique acX r (unused r hr) gb gz (bd_bd u) cz same
        conv at eq => lhs; rw [parts,bd_sum,zero,add_zero]
        exact eq
      have ej : j = w := by
        apply unique j
        refine ⟨sj,?_⟩
        intro s hs
        have eq := same s hs
        conv at eq => lhs; rw [parts,bd_sum,eb]
        rw [fill]
        change bd j s = z s + (-1) * bd h s
        omega
      rw [parts,eb,ej]

end W112.CoverAssembly
