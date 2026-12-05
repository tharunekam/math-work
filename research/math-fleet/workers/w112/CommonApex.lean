import CoverProjection
import SelectFacets

/-! A common outside vertex and a family of unused ridges covering all high-incidence
top faces suffice for an acyclic extension on the original vertices. -/

namespace W112.CommonApex

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverChains
open W112.CoverProjection W112.SelectFacets

variable {m p : ℕ}

private def tops (a : Fin m) (R : Family m) : Family m := R.image (insert a)

private def sectionChain (a : Fin m) (R : Family m) (z : Face m → ℤ) (t : Face m) : ℤ :=
  if a ∈ t ∧ t.erase a ∈ R then sgn t a * z (t.erase a) else 0

private theorem section_support (a : Fin m) (R : Family m) (z : Face m → ℤ) :
    Supported (tops a R) (sectionChain a R z) := by
  intro t h
  have neg : ¬(a ∈ t ∧ t.erase a ∈ R) := by
    rintro ⟨ha,he⟩
    exact h (Finset.mem_image.mpr ⟨t.erase a,he,Finset.insert_erase ha⟩)
  simp [sectionChain,neg]

private theorem section_value (a : Fin m) (R : Family m) (z : Face m → ℤ)
    {r : Face m} (hr : r ∈ R) (off : a ∉ r) :
    sectionChain a R z (insert a r) = sgn (insert a r) a * z r := by
  simp [sectionChain,off,hr]

private theorem section_boundary (a : Fin m) (R : Family m) (z : Face m → ℤ)
    {r : Face m} (hr : r ∈ R) (off : a ∉ r) : bd (sectionChain a R z) r = z r := by
  have without (t : Face m) (ht : a ∉ t) : sectionChain a R z t = 0 := by simp [sectionChain,ht]
  rw [bd_apex_supported a _ without off,section_value a R z hr off,←mul_assoc,sgn_square,one_mul]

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

/-- The registered extension conclusion in every dimension at least two. -/
theorem extend_of_common_apex {X R : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+2)) (acX : Acyclic X) (a : Fin m)
    (degrees : ∀ r ∈ R, r.card=p+2) (off : ∀ r ∈ R, a ∉ r)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R (p+2)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=p+2 → s ∈ Y := by
  classical
  apply (extension_iff_selected_columns hX dimX acX).2
  obtain ⟨J,hJ,fresh,coords⟩ := choose_avoiding_columns (by omega : 0<p+2) hX cover
  let U := tops a R
  have kinds {t : Face m} (ht : t ∈ J) : t.card=p+3 ∧ avoids R t :=
    (Finset.mem_filter.mp (hJ ht)).2
  have uinfo {t : Face m} (ht : t ∈ U) : t.card=p+3 ∧ t ∉ X := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨by rw [Finset.card_insert_of_notMem (off r hr),degrees r hr],
      unused r hr a (off r hr)⟩
  have apart {t : Face m} (hj : t ∈ J) (hu : t ∈ U) : False := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
    exact (kinds hj).2 r hr (Finset.subset_insert _ _)
  refine ⟨J ∪ U,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with j | u
    · exact ⟨(kinds j).1,fresh t j⟩
    · exact uinfo u
  · intro z gz cz
    let h := sectionChain a R z
    have sh : Supported U h := section_support a R z
    have gh : Grade (p+3) h := by
      intro t ht
      by_contra ne
      exact ht (sh t (fun hu => ne (uinfo hu).1))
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
      change z r + (-1) * bd (sectionChain a R z) r = 0
      rw [section_boundary a R z hr (off r hr)]
      ring
    obtain ⟨f,gf,fill,away⟩ := fill_avoiding_ridges a R degrees off d gd cd vanish
    have sf : Supported (candidates R (p+2)) f := by
      intro t ht
      by_contra nz
      apply ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,gf t nz,?_⟩
      intro r hr sub
      exact nz (away t ⟨r,hr,sub⟩)
    obtain ⟨w,⟨sw,rep⟩,unique⟩ := coords f sf
    refine ⟨fun t => h t + w t,⟨?_,?_⟩,?_⟩
    · intro t nz
      by_cases hu : t ∈ U
      · exact ⟨Finset.mem_union_right _ hu,(uinfo hu).1⟩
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
        funext t
        by_cases ht : t ∈ U
        · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
          have zero : bd j r = 0 := by
            unfold bd
            apply Finset.sum_eq_zero
            intro v _
            have outside : insert v r ∉ J := fun hj => (kinds hj).2 r hr (Finset.subset_insert _ _)
            rw [sj _ outside,mul_zero]
          have gb : Grade (p+2) (bd u) := boundary_grade (fun t ht => (chain t ht).2)
          have eq := unused_coordinate_unique acX r (unused r hr) gb gz (bd_bd u) cz same
          have without (s : Face m) (hs : a ∉ s) : b s = 0 := by
            apply sb
            rintro mem
            obtain ⟨r',_,rfl⟩ := Finset.mem_image.mp mem
            exact hs (Finset.mem_insert_self _ _)
          have val : sgn (insert a r) a * b (insert a r) = z r := by
            conv at eq => lhs; rw [parts,bd_sum,zero,add_zero,bd_apex_supported a b without (off r hr)]
            exact eq
          change b (insert a r) = sectionChain a R z (insert a r)
          rw [section_value a R z hr (off r hr),←val,←mul_assoc,sgn_square,one_mul]
        · rw [sb t ht,sh t ht]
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

/-- The full positive-dimensional registered hypotheses plus the common-apex cover. -/
theorem registered_extension_of_common_apex {n : ℕ} {X R : Family m} (hn : 0<n)
    (hX : IsComplex X) (dimX : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (acX : Acyclic X) (a : Fin m) (degrees : ∀ r ∈ R, r.card=n)
    (off : ∀ r ∈ R, a ∉ r)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact dimension_one X hX dimX verts acX
    | succ p => exact extend_of_common_apex hX dimX acX a degrees off unused cover

end W112.CommonApex
