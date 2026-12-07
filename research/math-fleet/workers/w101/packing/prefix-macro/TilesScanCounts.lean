import ScanCells
import OMAStatements.S_mo_314229

namespace OblongPacking

/-- Direct consequence for the registered meaning of a square tiled by oblongs. -/
theorem registered_tiles_scan_counts (K : Finset ℕ) (positive : ∀ k ∈ K, 0 < k)
    (tiled : OMA.S_mo_314229.Tiles K) :
    ∃ S : ℕ, 0 < S ∧ ∀ r, ∃ t, AttainableScanCount K S t ∧ t ≠ r := by
  obtain ⟨S,hS,x,y,rot,bounds,cover⟩ := tiled
  obtain ⟨k,⟨hk,_⟩,_⟩ := cover 0 hS 0 hS
  refine ⟨S,hS,?_⟩
  intro r
  apply alternative_scan_count_of_cells K S ⟨k,hk⟩ x y
    (fun j => OMA.S_mo_314229.wd j (rot j)) (fun j => OMA.S_mo_314229.ht j (rot j))
    positive _ bounds cover r
  intro j _
  cases rot j <;> simp [OMA.S_mo_314229.wd, OMA.S_mo_314229.ht]

end OblongPacking
