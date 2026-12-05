import BinarySecondWeight
import SecondWeightApplication

/-! The second-weight bound on bad cofaces gives the registered integral
extension conclusion on the original vertices. -/
namespace W112.SecondWeight

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.Quantitative

/-- At most 2(m−n)−2 top cofaces each containing three or more missing ridges
suffice for a same-vertex integral-acyclic completion of the same dimension. -/
theorem registered_extension_of_second_weight_bound {m n : ℕ} {X : Family m}
    (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n)
    (verts : ∀ v : Fin m, {v} ∈ X) (ac : Acyclic X)
    (few : (badCofaces X n).card ≤ 2*(m-n)-2) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ t : Face m, t.card=n → t ∈ Y := by
  by_cases small : m ≤ n+3
  · exact small_codimension_extension small hn hX hd ac
  · exact registered_extension_of_second_weight hn hX hd verts ac
      (W112.BinarySecondWeight.classification (by omega)) few

end W112.SecondWeight
