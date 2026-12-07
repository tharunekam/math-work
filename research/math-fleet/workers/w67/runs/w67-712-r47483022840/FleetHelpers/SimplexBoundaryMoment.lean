import FleetHelpers.OddSimplexAverage
import FleetHelpers.CliqueBoundaryUnion
import FleetHelpers.CliqueEndpoints

namespace FleetHelpers.SimplexBoundaryMoment

open Finset FleetHelpers.CliqueSwaps FleetHelpers.CliqueDegrees FleetHelpers.CliqueSwapLoss
open FleetHelpers.OddSimplexFaces FleetHelpers.CliqueBoundaryUnion FleetHelpers.CliqueRecursion
open FleetHelpers.CliqueFaces FleetHelpers.CliqueEndpoints

variable {V : Type*} [DecidableEq V]

theorem faces_at_simplex (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) (card : Q.card=r+1) :
    (deletionPoints F r Q).card = (edgesOn F r Q).card := by
  classical
  apply card_bij (fun x _ => Q.erase x)
  · intro x hx
    obtain ⟨mem, good⟩ := deletion_mem.mp hx
    have size : (Q.erase x).card = r := by rw [card_erase_of_mem mem,card]; omega
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _,size⟩,(clique_at_rank size).mp good⟩
  · intro x hx y hy eq
    by_contra ne
    have z : x ∈ Q.erase y := mem_erase.mpr ⟨ne,(deletion_mem.mp hx).1⟩
    rw [← eq] at z
    exact (mem_erase.mp z).1 rfl
  · intro e he
    obtain ⟨inside,edge⟩ := mem_filter.mp he
    obtain ⟨sub,size⟩ := mem_powersetCard.mp inside
    have one : (Q \ e).card=1 := by rw [card_sdiff_of_subset sub,card,size]; omega
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have mx : x ∈ Q \ e := by rw [hx]; simp
    obtain ⟨inQ,out⟩ := mem_sdiff.mp mx
    have eq : Q.erase x=e := by
      ext y
      constructor
      · intro yy
        by_contra missing
        have gap := mem_sdiff.mpr ⟨(mem_erase.mp yy).2,missing⟩
        have same : y=x := by simpa [hx] using (show y ∈ Q \ e from gap)
        exact (mem_erase.mp yy).1 same
      · intro ye
        exact mem_erase.mpr ⟨fun same => out (same ▸ ye),sub ye⟩
    refine ⟨x,deletion_mem.mpr ⟨inQ,?_⟩,eq⟩
    rw [eq]
    exact (clique_at_rank size).mpr edge

theorem boundary_count_simplex {n : ℕ} (F : Finset (Finset (Fin n))) (a : ℕ) :
    (∑ A ∈ (univ : Finset (Fin n)).powersetCard a,
      (yes F (a+1) A).card*(no F (a+1) A).card) =
    ∑ Q ∈ (univ : Finset (Fin n)).powersetCard (a+2),
      (edgesOn F (a+1) Q).card*((a+2)-(edgesOn F (a+1) Q).card) := by
  classical
  have eq := boundary_by_union F (a+1) a
  simp only [Finset.sum_coe_sort] at eq
  rw [eq]
  apply sum_congr rfl
  intro Q hQ
  have size := (mem_powersetCard.mp hQ).2
  have sub : deletionPoints F (a+1) Q ⊆ Q := fun x hx => (deletion_mem.mp hx).1
  rw [card_sdiff_of_subset sub,size,faces_at_simplex F (a+1) Q size]

theorem opposite_bound {n : ℕ} (F : Finset (Finset (Fin n))) (a : ℕ) (uniform : F.IsUniform (a+1)) :
    n.choose a * (∑ Q ∈ (univ : Finset (Fin n)).powersetCard (a+2),
      (edgesOn F (a+1) Q).card*((a+2)-(edgesOn F (a+1) Q).card)) ≤
    ((a+1)*F.card)*(n.choose a*(n-a)-(a+1)*F.card) := by
  classical
  have left : cliques F (a+1) a = (univ : Finset (Fin n)).powersetCard a := by
    ext A
    constructor
    · intro h
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_cliques.mp h).1⟩
    · intro h
      have sz := (mem_powersetCard.mp h).2
      exact mem_cliques.mpr ⟨sz,full_of_lt (by omega)⟩
  have bound := opposite_counts (cliques F (a+1) a)
    (fun A => (yes F (a+1) A).card) (fun A => (no F (a+1) A).card) (n-a)
    (fun A hA => by simpa [Fintype.card_fin,(mem_cliques.mp hA).1] using degree_partition F (a+1) A)
  have total := sum_partition F (a+1) a
  rw [base_count,edge_count F uniform] at total
  have badsum : failed F (a+1) a = n.choose a*(n-a)-(a+1)*F.card := by omega
  rw [count_extensions] at bound
  change count F (a+1) a * _ ≤ ((a+1)*count F (a+1) (a+1))*failed F (a+1) a at bound
  rw [base_count,edge_count F uniform,badsum,left,boundary_count_simplex] at bound
  exact bound

theorem split_loss {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) (uniform : F.IsUniform r)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    (∑ Q ∈ (univ : Finset (Fin n)).powersetCard (r+1),
      (edgesOn F r Q).card*((r+1)-(edgesOn F r Q).card)) =
    F.card*(n-r) + ∑ Q ∈ (univ : Finset (Fin n)).powersetCard (r+1),
      (edgesOn F r Q).card*(r-(edgesOn F r Q).card) := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard (r+1)
  have count : (∑ Q ∈ U, (edgesOn F r Q).card) = F.card*(n-r) := by
    simp_rw [OddSimplexAverage.inside_eq F r uniform]
    simpa [U] using SubsetSampling.incidence F r (r+1) (by omega) uniform
  rw [← count, ← sum_add_distrib]
  apply sum_congr rfl
  intro Q hQ
  let b := (edgesOn F r Q).card
  have cap : b ≤ r := degree_cap F r Q (mem_powersetCard.mp hQ).2 safe
  have diff : r+1-b = 1+(r-b) := by omega
  change b*((r+1)-b) = b+b*(r-b)
  rw [diff,mul_add,mul_one]

theorem finite_odd_bound {n : ℕ} (F : Finset (Finset (Fin n))) (a : ℕ) (odd : Odd (a+1))
    (uniform : F.IsUniform (a+1)) (safe : ¬F.ContainsCompleteHypergraph (a+1) (a+2)) :
    n.choose a * ((n-(a+2))*(F.card*(n-(a+1)))+2*(F.card*(n-(a+1)).choose 2)) ≤
    (n-(a+2))*(((a+1)*F.card)*(n.choose a*(n-a)-(a+1)*F.card))+
      n.choose a*(n.choose (a+3)*((a+1)*(a+2))) := by
  classical
  have moments := opposite_bound F a uniform
  rw [split_loss F (a+1) uniform safe] at moments
  have average := OddSimplexAverage.aggregate F (a+1) odd uniform safe
  simp only [Fintype.card_fin] at average
  have h := Nat.mul_le_mul_left (n-(a+2)) moments
  have g := Nat.mul_le_mul_left (n.choose a) average
  nlinarith only [h,g]

end FleetHelpers.SimplexBoundaryMoment

