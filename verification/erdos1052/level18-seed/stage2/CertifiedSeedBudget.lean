import SeedChildBudget
import SeedProgressionBound

namespace CertifiedSeedBudget

/-- The 65,536 checked dyadic progression terms give a lower bound on every
seed. One seed must contribute zero. If all the children are in the two sign
classes then at least three seeds contribute zero. -/
theorem outside {rows : List (Nat × Nat)} {m e outside : Nat} (positive : 0 < m)
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
    (children : Nat × Nat → List Nat)
    (form : ∀ v ∈ rows, v.1+1 = 2*(children v).prod*53^v.2)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    ((2 ≤ rows.length → e-m+9 ≤ outside) ∧ (4 ≤ rows.length → e-m+13 ≤ outside)) ∧
    (SeedChildBudget.OffClass rows children ∨
      (e-m+19 ≤ outside ∧ (4 ≤ rows.length → e-m+21 ≤ outside))) := by
  let P : Nat := 34359738370
  have lower (v) (hv : v ∈ rows) : P ≤ v.1 := by
    obtain ⟨hq, divisor, residue⟩ := seed v hv
    exact SeedProgressionBound.divisor_lower_bound hq residue divisor
  constructor
  · obtain ⟨p, marked, _, _⟩ := SeedProductResidue.zero_row positive factorization
      (fun v hv => ⟨(children v).prod, form v hv⟩)
    let select := fun v : Nat × Nat => decide (v.2=0)
    have marks : MarkedNonDonors.ValidMarks rows select P :=
      fun v hv hs => ⟨lower v hv, of_decide_eq_true hs⟩
    have count : 1 ≤ (rows.filter select).length := by
      apply List.length_pos_of_mem (a := (p,0))
      exact List.mem_filter.mpr ⟨marked,rfl⟩
    have residuals : DonorBudget.LargeResiduals rows := by
      intro v hv
      obtain ⟨hq, divisor, residue⟩ := seed v hv
      have b := ResidualFull.exceeds1025 hq divisor residue (form v hv)
      have r := ResidualCofactor.mod_four residue (form v hv)
      exact ⟨(children v).prod, by omega, form v hv⟩
    have gap (t d : Nat) (rest : t ≤ rows.length-1)
        (threshold : 53^d+1 < 2*P^1*2057^t) : e-m+(d+1) ≤ outside := by
      have bound := MarkedNonDonors.component_gap rows select P 1 t d m residuals
        marks count rest factorization threshold
      omega
    exact ⟨fun h => gap 1 8 (by omega) (by decide +kernel),
      fun h => gap 3 12 (by omega) (by decide +kernel)⟩
  · rcases SeedChildBudget.outside_of_thresholds positive seed children form
        factorization component balance with found | gap
    · exact Or.inl found
    · right
      exact ⟨gap P 0 18 (fun v hv _ => lower v hv) (Nat.zero_le _) (by decide +kernel),
        fun h => gap P 1 20 (fun v hv _ => lower v hv) (by omega) (by decide +kernel)⟩

end CertifiedSeedBudget
