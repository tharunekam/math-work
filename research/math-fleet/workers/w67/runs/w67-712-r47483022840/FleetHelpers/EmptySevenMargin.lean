import FleetHelpers.TripleRamseyBuild
import FleetHelpers.SubsetSampling
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers.EmptySevenMargin

open Finset FleetHelpers.RamseyReservoir

noncomputable def independent {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := by
  classical
  exact ((univ : Finset (Fin n)).powersetCard 7).filter fun S =>
    ∀ e⊆S,e.card=3 → e∉F

theorem hit {n : ℕ} (F : Finset (Finset (Fin n))) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (U : Finset (Fin n)) (room : reserve 21 0≤U.card) :
    ∃ S∈independent F,S⊆U := by
  classical
  let c := fun e : Finset (Fin n) => decide (e∉F)
  rcases mono_triples c U room with ⟨S,sub,sz,mono⟩|⟨S,sub,sz,mono⟩
  · exfalso
    apply safe
    refine ⟨S,sz,?_⟩
    intro e he
    obtain ⟨inc,three⟩ := Finset.mem_powersetCard.mp he
    simpa [c] using mono e inc three
  · refine ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩,?_⟩,sub⟩
    intro e inc three
    simpa [c] using mono e inc three

theorem multiplicity {n M : ℕ} (F : Finset (Finset (Fin n))) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (room : reserve 21 0≤M) (seven : 7≤M) (order : M≤n) :
    n.choose 7 ≤ (independent F).card*M.choose 7 := by
  classical
  let K := independent F
  let U := (univ : Finset (Fin n)).powersetCard M
  have uniform (t) (ht : t∈K) : t.card=7 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
  have bound (Q) (hQ : Q∈U) : 1≤(SubsetSampling.inside K Q).card := by
    obtain ⟨T,mem,inc⟩ := hit F safe Q ((Finset.mem_powersetCard.mp hQ).2.symm ▸ room)
    exact Finset.card_pos.mpr ⟨T,Finset.mem_filter.mpr ⟨mem,inc⟩⟩
  have a := Finset.sum_le_sum bound
  have incid := SubsetSampling.incidence K 7 M seven uniform
  have mass : n.choose M≤K.card*(n-7).choose (M-7) := by
    simpa only [U,Finset.sum_const,nsmul_eq_mul,Nat.mul_one,Finset.card_powersetCard,
      Finset.card_univ,Fintype.card_fin,incid] using a
  have pos : 0<(n-7).choose (M-7) := Nat.choose_pos (by omega)
  have id := Nat.choose_mul (n:=n) (k:=M) (s:=7) seven
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    n.choose 7*(n-7).choose (M-7) = n.choose M*M.choose 7 := id.symm
    _ ≤ (K.card*(n-7).choose (M-7))*M.choose 7 := Nat.mul_le_mul_right _ mass
    _ = _ := by ring

theorem fraction {n : ℕ} (F : Finset (Finset (Fin n))) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (large : reserve 21 0 ≤ n) :
    (1:ℝ)/((reserve 21 0).choose 7 : ℝ) ≤ ((independent F).card : ℝ)/(n.choose 7 : ℝ) := by
  have seven : 7≤reserve 21 0 := by decide
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos seven)
    (by exact_mod_cast Nat.choose_pos (seven.trans large))).mpr
  rw [one_mul]
  exact_mod_cast multiplicity F safe le_rfl seven large

/-- The coefficient of a specific unavoidable type yields an explicit
improvement over the largest coefficient in an averaged certificate. -/
theorem retained_column {ι : Type*} [DecidableEq ι] (I : Finset ι) (w c : ι → ℝ)
    (x : ι) (hx : x∈I) (U gap q density : ℝ) (positive : ∀ i∈I,0≤w i)
    (mass : (∑ i∈I,w i)=1) (minimum : q≤w x) (loss : 0≤gap)
    (cap : ∀ i∈I,c i≤U) (exceptional : c x+gap≤U)
    (cert : density≤∑ i∈I,w i*c i) : density≤U-gap*q := by
  classical
  have row (i) (hi : i∈I) : c i+(if i=x then gap else 0)≤U := by
    by_cases eq : i=x
    · simpa [eq] using exceptional
    · simpa [eq] using cap i hi
  have summed := Finset.sum_le_sum (s:=I) fun i hi =>
    mul_le_mul_of_nonneg_left (row i hi) (positive i hi)
  have right : (∑ i∈I,w i*U)=U := by rw [← Finset.sum_mul,mass,one_mul]
  rw [right] at summed
  simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero] at summed
  have pick : (∑ i∈I,if i=x then w i*gap else 0)=w x*gap := by simp [hx]
  rw [pick] at summed
  nlinarith only [summed,cert,mul_le_mul_of_nonneg_right minimum loss]

end FleetHelpers.EmptySevenMargin
