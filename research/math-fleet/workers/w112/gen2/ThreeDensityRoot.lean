import ThreeDensityEquality
import StoppingShadows

/-! The original registered extension at the inclusive three-density boundary,
without any complete lower-layer hypothesis on the initial complex. -/
namespace W112.ThreeDensityRoot
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.StoppingFamilies

/-- Every registered input with at most 3(m−n) missing n-faces admits an
integral-acyclic extension in the same dimension on its original m vertices. -/
theorem registered_at_three_density {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n)
    (vertices : ∀v : Fin m,{v}∈X) (ha : Acyclic X)
    (few : (missing X n).card≤3*(m-n)) :
    ∃ Y : Finset (Finset (Fin m)),X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m),s.card=n → s∈Y := by
  classical
  by_cases small : m≤n+3
  · exact small_codimension_extension small hn hX hd ha
  by_cases one : n=1
  · subst n
    exact dimension_one X hX hd vertices ha
  by_cases two : n=2
  · subst n
    exact dimension_two X hX hd vertices ha
  have gap : (missing X n).card < (m-n+1)*(m-n+1) := calc
    _ ≤ 3*(m-n) := few
    _ ≤ (m-n+1)*(m-n) := Nat.mul_le_mul_right _ (by omega)
    _ < (m-n+1)*(m-n+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨Y,xy,cy,dy,ay,lower⟩ := W112.StoppingShadows.extend_lower_of_shadow_bounds
    (by omega : 3≤n) hX hd ha (Or.inl gap)
  have inc : missing Y n ⊆ missing X n := by
    intro s hs
    obtain ⟨ds,out⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds,fun h => out (xy h)⟩
  obtain ⟨Z,yz,cz,dz,az,full⟩ := W112.ThreeDensityEquality.extend_at_three_density
    (p:=n) (by omega) (by omega) (by omega) cy dy ay lower ((Finset.card_le_card inc).trans few)
  exact ⟨Z,xy.trans yz,cz,dz,az,full⟩

end W112.ThreeDensityRoot
