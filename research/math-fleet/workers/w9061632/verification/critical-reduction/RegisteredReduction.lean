import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
open scoped Classical
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B


end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1



/-! The pair budget for a finite linear space, and consequences for the Fin 13 census. -/
namespace E19Support12Budget
open Finset
open scoped BigOperators

theorem total_pairs {n : ℕ} (L : Finset (Finset (Fin n)))
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin n, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    ∑ b ∈ L, b.card.choose 2 = n.choose 2 := by
  classical
  have disjoint : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro p pa pb
    obtain ⟨sa,two⟩ := Finset.mem_powersetCard.mp pa
    obtain ⟨sb,_⟩ := Finset.mem_powersetCard.mp pb
    have sub : p ⊆ a ∩ b := fun v hv => Finset.mem_inter.mpr ⟨sa hv,sb hv⟩
    have le := Finset.card_le_card sub
    have bound := linear a ha b hb ne
    omega
  have allPairs : L.biUnion (fun b => b.powersetCard 2) = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,_,inB⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp inB).2⟩
    · intro hp
      have two := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
      obtain ⟨b,hb,hi,hj⟩ := cover i j ne
      apply Finset.mem_biUnion.mpr
      exact ⟨b,hb,Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩,two⟩⟩
  have count := congrArg Finset.card allPairs
  simpa only [Finset.card_biUnion disjoint,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using count

theorem savings (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) + L.card = 78 := by
  classical
  have removeDoubles : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1) = ∑ b ∈ L, (b.card.choose 2 - 1) := by
    apply Finset.sum_filter_of_ne
    intro b hb nonzero
    have lower := minimum b hb
    by_contra! small
    have two : b.card = 2 := by omega
    exact nonzero (by simp [two])
  have term (b : Finset (Fin 13)) (hb : b ∈ L) : (b.card.choose 2 - 1) + 1 = b.card.choose 2 := by
    have pos := Nat.choose_pos (minimum b hb)
    omega
  calc
    _ = (∑ b ∈ L, (b.card.choose 2 - 1)) + ∑ _b ∈ L, 1 := by simp [removeDoubles]
    _ = ∑ b ∈ L, ((b.card.choose 2 - 1) + 1) := Finset.sum_add_distrib.symm
    _ = ∑ b ∈ L, b.card.choose 2 := Finset.sum_congr rfl term
    _ = 78 := (total_pairs L linear cover).trans (by decide)

theorem budget_23 (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (size : 55 ≤ L.card) : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1) ≤ 23 := by
  have exactTotal := savings L minimum linear cover
  omega

theorem profile (S : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) :
    ∑ b ∈ S, (b.card.choose 2 - 1) = 2*S.card + 3*(S.filter (fun b => b.card=4)).card +
      7*(S.filter (fun b => b.card=5)).card := by
  classical
  have per {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 5) :
      r.choose 2 - 1 = 2 + (if r=4 then 3 else 0) + (if r=5 then 7 else 0) := by
    interval_cases r <;> decide
  have sumTest (r v : ℕ) :
      (∑ b ∈ S, if b.card=r then v else 0) = v*(S.filter (fun b => b.card=r)).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  calc
    _ = ∑ b ∈ S, (2 + (if b.card=4 then 3 else 0) + (if b.card=5 then 7 else 0)) :=
      Finset.sum_congr rfl (fun b hb => per (sizes b hb).1 (sizes b hb).2)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumTest,sumTest]; simp [Nat.mul_comm]

theorem eleven_all_triples (S : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) (count : S.card = 11)
    (budget : ∑ b ∈ S, (b.card.choose 2 - 1) ≤ 23) : ∀ b ∈ S, b.card = 3 := by
  classical
  have eq := profile S sizes
  rw [count] at eq
  intro b hb
  have interval := sizes b hb
  by_cases four : b.card = 4
  · have positive : 0 < (S.filter (fun u => u.card=4)).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,four⟩⟩
    omega
  by_cases five : b.card = 5
  · have positive : 0 < (S.filter (fun u => u.card=5)).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,five⟩⟩
    omega
  omega

end E19Support12Budget


/-! Pulling an explicit coloring of a canonical block family back to a finite linear space. -/
namespace E19Support12Certificate


/-- Add every two-point block that is not covered by a (fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card) line. -/
private theorem mem_large {L : (Finset (Finset (Fin 13)))} {a : (Finset (Fin 13))} :
    a ∈ (fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card) L ↔ a ∈ L ∧ 3 ≤ a.card := Finset.mem_filter

private theorem clash {L : (Finset (Finset (Fin 13)))}
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : (Finset (Fin 13))} (ha : a ∈ L) (hb : b ∈ L) (two : a.card = 2)
    (big : 3 ≤ b.card) : ¬ a ⊆ b := by
  intro sub
  have ne : a ≠ b := by
    intro eq
    rw [eq] at two
    omega
  have bound := linear a ha b hb ne
  rw [Finset.inter_eq_left.mpr sub,two] at bound
  omega

theorem completion_large {L : (Finset (Finset (Fin 13)))}
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : (Fin 13), i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    (fun S : (Finset (Finset (Fin 13))) => S ∪ Finset.univ.filter (fun b : Finset (Fin 13) => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)) ((fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card) L) = L := by
  classical
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (mem_large.mp h).1
    obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp two
    obtain ⟨b,hb,hi,hj⟩ := cover i j ne
    have sub : a ⊆ b := by
      rw [eq]
      exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
    by_cases big : 3 ≤ b.card
    · exact False.elim (free b (mem_large.mpr ⟨hb,big⟩) sub)
    · have same : a = b := Finset.eq_of_subset_of_card_le sub (by omega)
      exact same.symm ▸ hb
  · intro ha
    by_cases big : 3 ≤ a.card
    · exact Finset.mem_union_left _ (mem_large.mpr ⟨ha,big⟩)
    · have lo := minimum a ha
      have two : a.card = 2 := by omega
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,fun b hb =>
        clash linear ha (mem_large.mp hb).1 two (mem_large.mp hb).2⟩

private theorem reflects_subset (e : (Fin 13) ↪ (Fin 13)) {a b : (Finset (Fin 13))}
    (h : a.map e ⊆ b.map e) : a ⊆ b := by
  intro v hv
  have image : e v ∈ b.map e := h (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
  obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp image
  exact e.injective eq ▸ hw

theorem mapped_mem (e : (Fin 13) ↪ (Fin 13)) {L S : (Finset (Finset (Fin 13)))}
    (form : ((fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card) L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a : (Finset (Fin 13))} (ha : a ∈ L) : a.map e ∈ (fun S : (Finset (Finset (Fin 13))) => S ∪ Finset.univ.filter (fun b : Finset (Fin 13) => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)) S := by
  classical
  subst S
  by_cases big : 3 ≤ a.card
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,mem_large.mpr ⟨ha,big⟩,rfl⟩)
  · have lo := minimum a ha
    have two : a.card = 2 := by omega
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · simpa using two
    · intro u hu sub
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact clash linear ha (mem_large.mp hv).1 two (mem_large.mp hv).2 (reflects_subset e sub)

end E19Support12Certificate

/-!
# The 12-point (fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card)-block support case of Erdős 19

The three subproblems concern classification of irreducible obstructions to
five colors, extension from their four intersection profiles, and eleven critical triples.
An obstruction is irreducible when deleting any one (fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card) line permits five
colors. Vertex masks use the bits numbered 0 through 12.
Kirchweger, Peitl and Szeider, SAT 2023, Theorem 14, independently verified
the 13-point, at-least-55-line range by SAT modulo symmetries.
-/

namespace E19SupportTwelve
open Finset
open scoped BigOperators

private theorem critical_subset (F : (Finset (Finset (Fin 13)))) (bad : ¬ (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) F 5) :
    ∃ C ⊆ F, (fun S : (Finset (Finset (Fin 13))) => ¬ (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) S 5 ∧ ∀ b ∈ S, (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) (S.erase b) 5) C := by
  classical
  let valid := F.powerset.filter fun C => ¬ (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) C 5
  have full : F ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl F),bad⟩
  obtain ⟨C,hmem,smallest⟩ := Finset.exists_min_image valid Finset.card ⟨F,full⟩
  obtain ⟨sub,badC⟩ := Finset.mem_filter.mp hmem
  have contained : C ⊆ F := Finset.mem_powerset.mp sub
  refine ⟨C,contained,badC,?_⟩
  intro b hb
  by_contra failed
  have prev : C.erase b ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans contained),failed⟩
  have le := smallest _ prev
  have positive := Finset.card_pos.mpr ⟨b,hb⟩
  rw [Finset.card_erase_of_mem hb] at le
  omega

private theorem feasible_subset {C F : (Finset (Finset (Fin 13)))} (sub : C ⊆ F) (good : (fun S : (Finset (Finset (Fin 13))) => (∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) ∧ (fun S : (Finset (Finset (Fin 13))) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) S ∧ (S.biUnion id).card ≤ 12 ∧ (∑ b ∈ S, (b.card.choose 2 - 1)) ≤ 23) F) :
    (fun S : (Finset (Finset (Fin 13))) => (∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) ∧ (fun S : (Finset (Finset (Fin 13))) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) S ∧ (S.biUnion id).card ≤ 12 ∧ (∑ b ∈ S, (b.card.choose 2 - 1)) ≤ 23) C := by
  classical
  obtain ⟨sizes,linear,support,cost⟩ := good
  refine ⟨fun b hb => sizes b (sub hb),fun a ha b hb => linear a (sub ha) b (sub hb),?_,?_⟩
  · apply le_trans (Finset.card_le_card ?_) support
    intro v hv
    obtain ⟨b,hb,inB⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨b,sub hb,inB⟩
  · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun b _ _ => Nat.zero_le ((b.card.choose 2 - 1)))) cost

private theorem move_support (e : Equiv.Perm (Fin 13)) (F : (Finset (Finset (Fin 13)))) :
    (((fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e F).biUnion id).card = (F.biUnion id).card := by
  classical
  have eq : ((fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
    ext v
    constructor
    · intro hv
      obtain ⟨b,hb,vb⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨u,hu,eu⟩ := Finset.mem_map.mp vb
      exact Finset.mem_map.mpr ⟨u,Finset.mem_biUnion.mpr ⟨a,ha,hu⟩,eu⟩
    · intro hv
      obtain ⟨u,hu,eu⟩ := Finset.mem_map.mp hv
      obtain ⟨a,ha,ua⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr
        ⟨a.map e.toEmbedding,Finset.mem_image.mpr ⟨a,ha,rfl⟩,Finset.mem_map.mpr ⟨u,ua,eu⟩⟩
  rw [eq,Finset.card_map]

private theorem move_card (e : Equiv.Perm (Fin 13)) (F : (Finset (Finset (Fin 13)))) : ((fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e F).card = F.card :=
  Finset.card_image_of_injOn (Finset.map_injective e.toEmbedding).injOn

private theorem move_feasible (e : Equiv.Perm (Fin 13)) (F : (Finset (Finset (Fin 13)))) (good : (fun S : (Finset (Finset (Fin 13))) => (∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) ∧ (fun S : (Finset (Finset (Fin 13))) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) S ∧ (S.biUnion id).card ≤ 12 ∧ (∑ b ∈ S, (b.card.choose 2 - 1)) ≤ 23) F) :
    (fun S : (Finset (Finset (Fin 13))) => (∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) ∧ (fun S : (Finset (Finset (Fin 13))) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) S ∧ (S.biUnion id).card ≤ 12 ∧ (∑ b ∈ S, (b.card.choose 2 - 1)) ≤ 23) ((fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e F) := by
  classical
  obtain ⟨sizes,lin,supp,cost⟩ := good
  refine ⟨?_,?_,(move_support e F).le.trans supp,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa using sizes a ha
  · intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    rw [← Finset.map_inter,Finset.card_map]
    exact lin x hx y hy (fun eq => ne (congrArg (Finset.map e.toEmbedding) eq))
  · change (∑ b ∈ F.image (fun a => a.map e.toEmbedding), (b.card.choose 2 - 1)) ≤ 23
    rw [Finset.sum_image (Finset.map_injective e.toEmbedding).injOn]
    simpa only [Finset.card_map] using cost

private theorem pull_completion (e : Equiv.Perm (Fin 13)) (L : (Finset (Finset (Fin 13))))
    (minimum : ∀ b ∈ L, 2 ≤ b.card) (linear : (fun S : (Finset (Finset (Fin 13))) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) L)
    (pass : (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) ((fun S : (Finset (Finset (Fin 13))) => S ∪ Finset.univ.filter (fun b : Finset (Fin 13) => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)) ((fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e ((fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card) L))) 13) :
    (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) L 13 := by
  classical
  obtain ⟨c,hc⟩ := pass
  let atLine (a : L) : (fun S : (Finset (Finset (Fin 13))) => S ∪ Finset.univ.filter (fun b : Finset (Fin 13) => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)) ((fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e ((fun L : (Finset (Finset (Fin 13))) => L.filter fun b => 3 ≤ b.card) L)) :=
    ⟨a.val.map e.toEmbedding,E19Support12Certificate.mapped_mem e.toEmbedding rfl minimum linear a.property⟩
  refine ⟨fun a => c (atLine a),?_⟩
  intro a b diff meet
  apply hc
  · intro eq
    exact diff (Subtype.ext (Finset.map_injective e.toEmbedding (congrArg Subtype.val eq)))
  · change (a.val.map e.toEmbedding ∩ b.val.map e.toEmbedding).Nonempty
    rw [← Finset.map_inter]
    exact meet.map

end E19SupportTwelve

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
open scoped BigOperators

/-- Classify each irreducible five-color obstruction on at most ten lines by its universal lines or its regular intersection graph. -/
def H1 : Prop :=
  let V := Fin 13
  let Fam := Finset (Finset V)
  let Color := fun (S : Fam) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b
  let Critical := fun S : Fam => ¬ Color S 5 ∧ ∀ b ∈ S, Color (S.erase b) 5
  let Linear := fun S : Fam => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1
  let Feasible := fun S : Fam => (∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) ∧ Linear S ∧ (S.biUnion id).card ≤ 12 ∧ (∑ b ∈ S, (b.card.choose 2 - 1)) ≤ 23
  let move := fun (e : Equiv.Perm V) (S : Fam) => S.image fun b => b.map e.toEmbedding
  let normal := fun S : Fam => ∀ b ∈ S, ∀ x ∈ b, x.val < 12
  let shape := fun S : Fam =>
    let degree := fun b : Finset V => ((S.erase b).filter fun a => (a ∩ b).Nonempty).card
    let universal := (S.filter fun b => degree b + 1 = S.card).card
    (S.card = 6 ∧ universal = 6) ∨ (S.card = 8 ∧ 3 ≤ universal) ∨
      (S.card = 9 ∧ 2 ≤ universal) ∨ (S.card = 10 ∧ (0 < universal ∨ ∀ b ∈ S, degree b = 7))
  ∀ C : Fam, Feasible C → C.card ≤ 10 → Critical C →
    ∃ e : Equiv.Perm V, normal (move e C) ∧ ¬ Color (move e C) 5 ∧ shape (move e C)

/-- Color the completions of feasible families containing one of the normalized incidence profiles. -/
def H2 : Prop :=
  let V := Fin 13
  let Fam := Finset (Finset V)
  let Color := fun (S : Fam) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b
  let Linear := fun S : Fam => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1
  let Feasible := fun S : Fam => (∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) ∧ Linear S ∧ (S.biUnion id).card ≤ 12 ∧ (∑ b ∈ S, (b.card.choose 2 - 1)) ≤ 23
  let completion := fun S : Fam => S ∪ Finset.univ.filter (fun b : Finset V => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)
  let normal := fun S : Fam => ∀ b ∈ S, ∀ x ∈ b, x.val < 12
  let shape := fun S : Fam =>
    let degree := fun b : Finset V => ((S.erase b).filter fun a => (a ∩ b).Nonempty).card
    let universal := (S.filter fun b => degree b + 1 = S.card).card
    (S.card = 6 ∧ universal = 6) ∨ (S.card = 8 ∧ 3 ≤ universal) ∨
      (S.card = 9 ∧ 2 ≤ universal) ∨ (S.card = 10 ∧ (0 < universal ∨ ∀ b ∈ S, degree b = 7))
  ∀ F : Fam, Feasible F → (F.biUnion id).card = 12 → F.card ≤ 11 →
    (∃ C ⊆ F, normal C ∧ ¬ Color C 5 ∧ shape C) → Color (completion F) 13

/-- Color the completed eleven-triple obstructions whose every single deletion admits five colors. -/
def H3 : Prop :=
  let V := Fin 13
  let Fam := Finset (Finset V)
  let Color := fun (S : Fam) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b
  let Critical := fun S : Fam => ¬ Color S 5 ∧ ∀ b ∈ S, Color (S.erase b) 5
  let Linear := fun S : Fam => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1
  let completion := fun S : Fam => S ∪ Finset.univ.filter (fun b : Finset V => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)
  ∀ F : Fam, Linear F → (F.biUnion id).card = 12 → F.card = 11 →
    (∀ b ∈ F, b.card = 3) → Critical F → Color (completion F) 13

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  classical
  intro classify extend last L minimum linear cover _ size _ upper maxLine bad support
  let F := L.filter fun b => 3 ≤ b.card
  have cardF : F.card ≤ 11 := upper
  have supportF : (F.biUnion id).card = 12 := support
  have good : (fun S : (Finset (Finset (Fin 13))) => (∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) ∧ (fun S : (Finset (Finset (Fin 13))) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) S ∧ (S.biUnion id).card ≤ 12 ∧ (∑ b ∈ S, (b.card.choose 2 - 1)) ≤ 23) F := by
    refine ⟨?_,?_,supportF.le,E19Support12Budget.budget_23 L minimum linear cover size⟩
    · intro b hb
      obtain ⟨inL,lo⟩ := Finset.mem_filter.mp hb
      exact ⟨lo,maxLine b inL⟩
    · intro a ha b hb
      exact linear a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  obtain ⟨C,sub,crit⟩ := E19SupportTwelve.critical_subset F bad
  have le := Finset.card_le_card sub
  by_cases small : C.card ≤ 10
  · obtain ⟨e,normal,uncolored,shape⟩ :=
      classify C (E19SupportTwelve.feasible_subset sub good) small crit
    have mapped : (fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e C ⊆ (fun (e : Equiv.Perm (Fin 13)) (S : (Finset (Finset (Fin 13)))) => S.image fun b => b.map e.toEmbedding) e F := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨a,sub ha,rfl⟩
    let movedF := F.image (fun a => a.map e.toEmbedding)
    let movedC := C.image (fun a => a.map e.toEmbedding)
    have movedGood := E19SupportTwelve.move_feasible e F good
    have movedTwelve := (E19SupportTwelve.move_support e F).trans supportF
    have movedCount := (E19SupportTwelve.move_card e F).le.trans cardF
    have completed := extend movedF movedGood movedTwelve movedCount
      ⟨movedC,mapped,normal,uncolored,shape⟩
    exact E19SupportTwelve.pull_completion e L minimum linear completed
  · have eleven : F.card = 11 := by omega
    have same : C = F := Finset.eq_of_subset_of_card_le sub (by omega)
    have critF : (fun S : (Finset (Finset (Fin 13))) => ¬ (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) S 5 ∧ ∀ b ∈ S, (fun (S : (Finset (Finset (Fin 13)))) (k : ℕ) => ∃ c : S → Fin k, ∀ a b : S, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) (S.erase b) 5) F := same ▸ crit
    have triple : ∀ b ∈ F, b.card = 3 :=
      E19Support12Budget.eleven_all_triples F good.1 eleven good.2.2.2
    have done := last F good.2.1 supportF eleven triple critF
    have reconstruction : (fun S : (Finset (Finset (Fin 13))) => S ∪ Finset.univ.filter (fun b : Finset (Fin 13) => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)) F = L :=
      E19Support12Certificate.completion_large minimum linear cover
    rw [reconstruction] at done
    exact done

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

#print axioms OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.main
