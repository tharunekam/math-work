import FleetHelpers.Nonmonochromatic
import FleetHelpers.BlowupDensity

/-! Joining equal copies of a clique-free family bounds the missing-edge count at multiples
of the permitted clique size. Mixed edges are all present. -/

namespace FleetHelpers.BalancedJoin

open Finset

def embed {q n : ℕ} (a : Fin q) : Fin n ↪ Fin q × Fin n :=
  ⟨fun v => (a,v), fun _ _ h => congrArg Prod.snd h⟩

def fiber {q n : ℕ} (S : Finset (Fin q × Fin n)) (a : Fin q) : Finset (Fin n) :=
  univ.filter fun v => (a,v) ∈ S

theorem fiber_total {q n : ℕ} (S : Finset (Fin q × Fin n)) :
    ∑ a : Fin q, (fiber S a).card = S.card := by
  have image_eq (a : Fin q) : (fiber S a).map (embed a) = S.filter fun x => x.1 = a := by
    ext x
    obtain ⟨c,v⟩ := x
    constructor
    · intro h
      obtain ⟨w,hw,he⟩ := mem_map.mp h
      change (a,w) = (c,v) at he
      cases he
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2,rfl⟩
    · intro h
      obtain ⟨hS,ha⟩ := mem_filter.mp h
      change c = a at ha
      subst c
      exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hS⟩,rfl⟩
  calc
    _ = ∑ a : Fin q, (S.filter fun x => x.1 = a).card := by
      apply sum_congr rfl
      intro a _
      rw [← image_eq,card_map]
    _ = _ := Nonmonochromatic.sum_class_sizes S

def missing {n : ℕ} (q r : ℕ) (H : Finset (Finset (Fin n))) :
    Finset (Finset (Fin q × Fin n)) :=
  univ.biUnion fun a : Fin q => ((univ.powersetCard r) \ H).image (fun e => e.map (embed a))

def edges {n : ℕ} (q r : ℕ) (H : Finset (Finset (Fin n))) :
    Finset (Finset (Fin q × Fin n)) := univ.powersetCard r \ missing q r H

theorem free {q n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hf : ¬ H.ContainsCompleteHypergraph r k) :
    ¬ (edges q r H).ContainsCompleteHypergraph r (q*(k-1)+1) := by
  rintro ⟨S,hS,full⟩
  have large : ∃ a : Fin q, k ≤ (fiber S a).card := by
    by_contra! small
    have counts : (∑ a : Fin q, (fiber S a).card) ≤ ∑ _a : Fin q, (k-1) := by
      apply sum_le_sum
      intro a _
      have := small a
      omega
    rw [fiber_total,hS] at counts
    simp at counts
  obtain ⟨a,ha⟩ := large
  obtain ⟨T,ht,sz⟩ := exists_subset_card_eq ha
  apply hf
  refine ⟨T,sz,?_⟩
  intro e he
  obtain ⟨et,ec⟩ := mem_powersetCard.mp he
  by_contra absent
  have inside : e.map (embed a) ⊆ S := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp (ht (et hv))).2
  have present := full (mem_powersetCard.mpr ⟨inside,(card_map _).trans ec⟩)
  apply (mem_sdiff.mp present).2
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨e,
    mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,absent⟩,rfl⟩⟩

theorem finite {q n r k : ℕ} (hrk : r ≤ k) :
    (q*n).choose r - Hypergraph.cliqueExtremalNumber (q*n) r (q*(k-1)+1) ≤
      q*(n.choose r - Hypergraph.cliqueExtremalNumber n r k) := by
  obtain ⟨H,hu,hf,hcard⟩ := exists_cliqueExtremalNumber_family n hrk
  have sub : H ⊆ (univ : Finset (Fin n)).powersetCard r := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have miss : (missing q r H).card ≤ q*(n.choose r - H.card) := calc
    _ ≤ ∑ a : Fin q, (((univ.powersetCard r) \ H).image (fun e => e.map (embed a))).card :=
      card_biUnion_le
    _ ≤ ∑ _a : Fin q, ((univ.powersetCard r) \ H).card :=
      sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [card_sdiff_of_subset sub]
  have unif : (edges q r H).IsUniform r := fun e he =>
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have good := Blowup.card_le_extremal_of_equiv finProdFinEquiv (edges q r H) unif (free hf)
  have ms : missing q r H ⊆ (univ : Finset (Fin q × Fin n)).powersetCard r := by
    intro e he
    obtain ⟨a,_,h⟩ := mem_biUnion.mp he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp (mem_sdiff.mp ht).1).2⟩
  have total := card_sdiff_add_card_eq_card ms
  change (edges q r H).card + (missing q r H).card = _ at total
  simp only [card_powersetCard,card_univ,Fintype.card_prod,Fintype.card_fin] at total
  rw [hcard] at miss
  omega

end FleetHelpers.BalancedJoin
