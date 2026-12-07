import FleetHelpers.BoseCoverFamily

namespace FleetHelpers.BoseCoverFamily

open Finset

/-- Every vertex needs at least m/2 incident triples on m=6t+4 vertices. -/
theorem cover_lower (t : ℕ) (B : Finset (Finset (Fin (6*t+4))))
    (uniform : ∀ b∈B,b.card=3)
    (cover : ∀ x y : Fin (6*t+4),x≠y → ∃ b∈B,x∈b ∧ y∈b) :
    (6*t+4)^2+2≤6*B.card := by
  classical
  let L := fun v : Fin (6*t+4) => B.filter fun b => v∈b
  have atVertex (v : Fin (6*t+4)) : 6*t+4 ≤ 2*(L v).card := by
    have cov : (univ.erase v) ⊆ (L v).biUnion (fun b => b.erase v) := by
      intro y hy
      have different : v≠y := (Finset.mem_erase.mp hy).1.symm
      obtain ⟨b,hb,hv,hyb⟩ := cover v y different
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hv⟩,
        Finset.mem_erase.mpr ⟨different.symm,hyb⟩⟩
    have bound : ((L v).biUnion (fun b => b.erase v)).card ≤ ∑ b∈L v,(b.erase v).card := by
      exact?
    have total : (∑ b∈L v,(b.erase v).card)=(L v).card*2 := calc
      _ = ∑ _b∈L v,2 := Finset.sum_congr rfl fun b hb => by
        obtain ⟨inB,point⟩ := Finset.mem_filter.mp (show b∈B.filter (fun e => v∈e) from hb)
        rw [Finset.card_erase_of_mem point,uniform b inB]
      _ = _ := by simp [nsmul_eq_mul]
    have ls : (univ.erase v).card=6*t+3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin]
      omega
    have h := (Finset.card_le_card cov).trans bound
    rw [ls,total] at h
    omega
  have sum : (∑ v : Fin (6*t+4),(L v).card) = 3*B.card := by
    dsimp [L]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _b∈B,3 := Finset.sum_congr rfl fun b hb => by
        rw [← Finset.card_filter]
        have eq : univ.filter (fun v : Fin (6*t+4) => v∈b)=b := by ext; simp
        rw [eq,uniform b hb]
      _ = _ := by simp [nsmul_eq_mul,Nat.mul_comm]
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin (6*t+4)))) (fun v _ => atVertex v)
  rw [← Finset.mul_sum,sum] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have residue : (6*t+4)*(6*t+4)=6*(6*t^2+8*t+2)+4 := by ring
  rw [pow_two]
  omega

theorem sharp_cover (t : ℕ) :
    ∃ B : Finset (Finset (Fin (6*t+4))), (∀ b∈B,b.card=3) ∧
      (∀ x y : Fin (6*t+4),x≠y → ∃ b∈B,x∈b ∧ y∈b) ∧
      6*B.card=(6*t+4)^2+2 := by
  obtain ⟨B,hu,hc,h⟩ := exists_cover t
  exact ⟨B,hu,hc,Nat.le_antisymm h (cover_lower t B hu hc)⟩

end FleetHelpers.BoseCoverFamily
