import C4GirthSixOrder
import C4ExactSphereCounting

/-! Order bounds for finite graphs with no four- or five-cycle. -/

namespace Erdos159Research

open SimpleGraph Finset
universe u
variable {V : Type u}

/-- Counting the exact second sphere and adjoining its center to an independent subset. -/
theorem min_degree_sub_two_le_twice_alpha_pred (G : SimpleGraph V) (S : Finset V)
    (d a : ℕ) (v : V) (hv : v ∈ S)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h5 : ¬ (cycleGraph 5).IsContained G)
    (hdeg : ∀ u ∈ S, d ≤ (neighborsInFinset G S u).card)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    d * (d - 2) ≤ 2 * (a - 1) := by
  classical
  let E := exactSecondNeighborSphere G S v
  have hES : E ⊆ S := exactSecondNeighborSphere_subset G S v
  have hgreedy : ∀ T : Finset V, T ⊆ E → T.Nonempty →
      ∃ x ∈ T, (neighborsInFinset G T x).card ≤ 1 := by
    intro T hTE hT
    obtain ⟨x, hx⟩ := hT
    exact ⟨x, hx, exactSecondNeighborSphere_degree_le_one G S v h4 h5 hTE (hTE hx)⟩
  obtain ⟨I, hIE, hi, hsize⟩ := independent_subset_of_hereditary_degree G 1 E hgreedy
  have hanti {x : V} (hx : x ∈ I) : ¬ G.Adj v x := by
    exact ((mem_exactSecondNeighborSphere G).mp (hIE hx)).2
  have hvI : v ∉ I := by
    intro hv'
    exact center_notMem_secondNeighborSphere G S v ((mem_exactSecondNeighborSphere G).mp (hIE hv')).1
  have hnew : G.IsIndepSet (insert v I : Finset V) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with heq | hxI
    · rcases Finset.mem_insert.mp hy with heq' | hyI
      · exact (hxy (heq.trans heq'.symm)).elim
      · rw [heq]
        exact hanti hyI
    · rcases Finset.mem_insert.mp hy with heq' | hyI
      · rw [heq']
        exact fun h => hanti hxI h.symm
      · exact hi hxI hyI hxy
  have hI := hα _ (Finset.insert_subset hv (hIE.trans hES)) hnew
  rw [Finset.card_insert_of_notMem hvI] at hI
  have count := minimum_degree_mul_sub_two_le_exactSecondNeighborSphere_card G S d v hv h4 hdeg
  change d * (d - 2) ≤ E.card at count
  omega

/-- A uniform order estimate allowing triangles. -/
theorem no_four_five_finset_order_bound (G : SimpleGraph V) (S : Finset V) (a : ℕ)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h5 : ¬ (cycleGraph 5).IsContained G)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    S.card ≤ a * (Nat.sqrt (2*a-1) + 2) := by
  classical
  let b := Nat.sqrt (2*a-1)
  have hsmall : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ v ∈ T, (neighborsInFinset G T v).card ≤ b+1 := by
    intro T hTS hT
    obtain ⟨v, hv⟩ := hT
    have hsingle : G.IsIndepSet ({v} : Finset V) := by simp
    have h1 := hα {v} (Finset.singleton_subset_iff.mpr (hTS hv)) hsingle
    simp only [Finset.card_singleton] at h1
    by_contra h
    have hd (u : V) (hu : u ∈ T) : b+2 ≤ (neighborsInFinset G T u).card := by
      have hn : ¬ (neighborsInFinset G T u).card ≤ b+1 := fun hh => h ⟨u,hu,hh⟩
      omega
    have hc := min_degree_sub_two_le_twice_alpha_pred G T (b+2) a v hv h4 h5 hd
      (fun K hKT hi => hα K (hKT.trans hTS) hi)
    rw [show b+2-2=b by omega] at hc
    have hs : 2*a-1 < (b+1)*(b+1) :=
      Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt (2*a-1)))
    have hcut : 2*(a-1)+1=2*a-1 := by omega
    have hsq : (b+1)*(b+1) = (b+2)*b+1 := by ring
    omega
  obtain ⟨I,hIS,hi,hcount⟩ := independent_subset_of_hereditary_degree G (b+1) S hsmall
  exact hcount.trans ((Nat.mul_le_mul_left (b+2) (hα I hIS hi)).trans_eq (Nat.mul_comm _ _))

/-- Forbidding both C₄ and C₅ forces a cubic bound for the square of the order. -/
theorem no_four_five_order_sq_le_sixteen_cube [Fintype V] (G : SimpleGraph V)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h5 : ¬ (cycleGraph 5).IsContained G) :
    (Fintype.card V)^2 ≤ 16 * G.indepNum^3 := by
  classical
  obtain ⟨I,hI⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
  have hcard := SimpleGraph.maximumIndepSet_card_eq_indepNum (G := G) I hI
  have h := no_four_five_finset_order_bound G Finset.univ G.indepNum h4 h5
    (fun K _ hK => (hI.maximum K hK).trans_eq hcard)
  rw [Finset.card_univ] at h
  let a := G.indepNum
  change Fintype.card V ≤ a * (Nat.sqrt (2*a-1) + 2) at h
  change (Fintype.card V)^2 ≤ 16*a^3
  by_cases ha : a=0
  · rw [ha] at h ⊢
    have hcard0 : Fintype.card V = 0 := by simpa using h
    simp [hcard0]
  have ha1 : 1 ≤ a := by omega
  have hr : Nat.sqrt (2*a-1) ≤ 2*a := (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
  have hs : Nat.sqrt (2*a-1) * Nat.sqrt (2*a-1) ≤ 2*a :=
    (Nat.sqrt_le _).trans (Nat.sub_le _ _)
  have hb : (Nat.sqrt (2*a-1)+2)^2 ≤ 16*a := by
    nlinarith only [hr,hs,ha1]
  calc
    (Fintype.card V)^2 ≤ (a*(Nat.sqrt (2*a-1)+2))^2 := Nat.pow_le_pow_left h 2
    _ = a^2*(Nat.sqrt (2*a-1)+2)^2 := by ring
    _ ≤ a^2*(16*a) := Nat.mul_le_mul_left _ hb
    _ = 16*a^3 := by ring

end Erdos159Research
