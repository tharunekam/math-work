import RidgeTransport
import PrivateCover

/-! A small unused cover in the registered same-vertex extension problem. -/
namespace W112.SmallCover

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverProjection
open W112.RidgeTransport W112.PrivateCover

variable {m n p : ℕ}

/-- Ridge-cover sections together with an actual order of connected exterior
graphs give an extension on exactly the registered vertex set. -/
theorem extend_of_removable_small_cover {X R : Family m} (hX : IsComplex X)
    (hd : HasDim X (p+2)) (ac : Acyclic X) (a : Fin m)
    (degree : ∀ r ∈ R, r.card=p+2) (budget : R.card ≤ m-(p+2))
    (order : Removable R)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R (p+2)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=p+2 → s ∈ Y := by
  classical
  apply extend_of_small_cover_filling hX hd ac degree budget unused cover
  intro z gz closed zero
  obtain ⟨f,gf,away,fill⟩ := fill_avoiding_of_removable a order degree z gz closed zero
  refine ⟨f,?_,fill⟩
  intro t ht
  by_contra nz
  apply ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,gf t nz,
    fun r hr sub => nz (away t ⟨r,hr,sub⟩)⟩

/-- Positive-dimensional registered conclusion if every three-missing-ridge
top simplex is covered by one of fewer than m−n unused ridges. -/
theorem registered_extension_of_small_cover {X R : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (ac : Acyclic X) (degree : ∀ r ∈ R, r.card=n) (budget : R.card < m-n)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact dimension_one X hX hd verts ac
    | succ p =>
      obtain ⟨t,_,ht⟩ := hd.1
      obtain ⟨a,_⟩ := Finset.card_pos.mp (by omega : 0<t.card)
      exact extend_of_removable_small_cover hX hd ac a degree budget.le
        (removable_of_small degree budget) unused cover

end W112.SmallCover
