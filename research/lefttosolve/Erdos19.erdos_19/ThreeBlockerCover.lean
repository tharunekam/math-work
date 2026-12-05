import PairIntersections
import ThreeBlockers

open Finset

namespace W64.PairPalette

private theorem majority_hit {n : ℕ} {e A B C : Finset (Fin n)} (two : e.card = 2)
    (a : (e ∩ A).Nonempty) (b : (e ∩ B).Nonempty) (c : (e ∩ C).Nonempty) :
    ∃ x ∈ e, (x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C) ∨ (x ∈ B ∧ x ∈ C) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨z,hz⟩ := c
  obtain ⟨xe,xa⟩ := mem_inter.mp hx
  obtain ⟨ye,yb⟩ := mem_inter.mp hy
  obtain ⟨ze,zc⟩ := mem_inter.mp hz
  by_cases xy : x = y
  · exact ⟨x,xe,Or.inl ⟨xa,xy.symm ▸ yb⟩⟩
  by_cases xz : x = z
  · exact ⟨x,xe,Or.inr (Or.inl ⟨xa,xz.symm ▸ zc⟩)⟩
  by_cases yz : y = z
  · exact ⟨y,ye,Or.inr (Or.inr ⟨yb,yz.symm ▸ zc⟩)⟩
  have sub : ({x,y,z} : Finset (Fin n)) ⊆ e := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨xe,ye,ze⟩
  have fresh : x ∉ ({y,z} : Finset (Fin n)) := by simp [xy,xz]
  have bound := card_le_card sub
  rw [card_insert_of_notMem fresh,card_pair yz,two] at bound
  omega

private theorem inter_insert_missed {n : ℕ} (e D : Finset (Fin n)) {z : Fin n} (hz : z ∉ e) :
    e ∩ insert z D = e ∩ D := by
  ext x
  simp only [mem_inter,mem_insert]
  constructor
  · rintro ⟨xe, rfl | xd⟩
    · exact (hz xe).elim
    · exact ⟨xe,xd⟩
  · exact fun h => ⟨h.1,Or.inr h.2⟩

private theorem one_in_pair {n : ℕ} (D : Finset (Fin n)) {t z : Fin n} (dt : t ∈ D) (dz : z ∉ D) :
    (({t,z} : Finset (Fin n)) ∩ D).card = 1 := by
  have eqn : ({t,z} : Finset (Fin n)) ∩ D = {t} := by
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h,xd⟩
      · exact h
      · exact (dz (h ▸ xd)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, dt⟩
  rw [eqn,card_singleton]

private theorem augment_unused {n : ℕ} (F : Finset (Finset (Fin n))) (A B C : Finset (Fin n))
    (pair : ∀ e ∈ F, e.card = 2) (la : 3 ≤ A.card) (lb : 3 ≤ B.card) (lc : 3 ≤ C.card)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (bc : (B ∩ C).card ≤ 1)
    (ha : ∀ e ∈ F, (e ∩ A).card = 1) (hb : ∀ e ∈ F, (e ∩ B).card = 1)
    (hc : ∀ e ∈ F, (e ∩ C).card = 1) {z t : Fin n} (za : z ∉ A) (zb : z ∉ B) (zc : z ∉ C)
    (unused : ∀ e ∈ F, z ∉ e) (ta : t ∈ A) (tb : t ∈ B) : F.card + 4 ≤ n := by
  classical
  let N : Finset (Fin n) := {t,z}
  let D := if t ∈ C then C else insert z C
  have tz : t ≠ z := fun h => za (h ▸ ta)
  have notOld : N ∉ F := fun old => unused N old (by simp [N])
  have narrow (e : Finset (Fin n)) (ez : z ∉ e) : e ∩ D = e ∩ C := by
    by_cases tc : t ∈ C
    · simp [D,tc]
    · simpa [D,tc] using inter_insert_missed e C ez
  have nch : (N ∩ D).card = 1 := by
    by_cases tc : t ∈ C
    · simpa [N,D,tc] using one_in_pair C tc zc
    · have tD : t ∉ insert z C := by simp [tz,tc]
      have h := one_in_pair (insert z C) (mem_insert_self z C) tD
      simpa only [N,D,if_neg tc,Finset.pair_comm z t] using h
  have dc : 3 ≤ D.card := by
    by_cases tc : t ∈ C
    · simpa [D,tc] using lc
    · exact lc.trans (card_le_card (show C ⊆ D by simpa [D,tc] using subset_insert z C))
  have bound := three_heavy_blockers_bound (insert N F) A B D
    (fun e he => (mem_insert.mp he).elim (fun h => h.symm ▸ (show N.card = 2 from card_pair tz)) (pair e))
    la lb dc ab (by rwa [narrow A za]) (by rwa [narrow B zb])
    (fun e he => (mem_insert.mp he).elim (fun h => h.symm ▸ (show (N ∩ A).card = 1 from one_in_pair A ta za)) (ha e))
    (fun e he => (mem_insert.mp he).elim (fun h => h.symm ▸ (show (N ∩ B).card = 1 from one_in_pair B tb zb)) (hb e))
    (fun e he => (mem_insert.mp he).elim (fun h => h.symm ▸ nch) (fun old => by rw [narrow e (unused e old)]; exact hc e old))
  rw [card_insert_of_notMem notOld] at bound
  omega

/-- Equality in the three-blocker count forces the blockers to cover
every ground point. -/
theorem three_blockers_cover {n : ℕ} (F : Finset (Finset (Fin n))) (A B C : Finset (Fin n))
    (pair : ∀ e ∈ F, e.card = 2) (la : 3 ≤ A.card) (lb : 3 ≤ B.card) (lc : 3 ≤ C.card)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (bc : (B ∩ C).card ≤ 1)
    (ha : ∀ e ∈ F, (e ∩ A).card = 1) (hb : ∀ e ∈ F, (e ∩ B).card = 1)
    (hc : ∀ e ∈ F, (e ∩ C).card = 1) (tight : F.card + 3 = n) : A ∪ B ∪ C = univ := by
  classical
  apply eq_univ_of_forall
  intro z
  by_contra missing
  have za : z ∉ A := fun h => missing (mem_union_left _ (mem_union_left _ h))
  have zb : z ∉ B := fun h => missing (mem_union_left _ (mem_union_right _ h))
  have zc : z ∉ C := fun h => missing (mem_union_right _ h)
  have aSize : A.card < n := by
    have sub : A ⊆ univ.erase z := fun x hx => mem_erase.mpr ⟨fun eqn => za (eqn ▸ hx),mem_univ _⟩
    have bound := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
    have zn := z.isLt
    omega
  have hit (e D : Finset (Fin n)) (one : (e ∩ D).card = 1) : (e ∩ D).Nonempty :=
    card_pos.mp (by omega)
  by_cases used : ∃ e ∈ F, z ∈ e
  · obtain ⟨e,he,ze⟩ := used
    obtain ⟨t,_,shape⟩ := pair_with_endpoint (pair e he) ze
    have partner (D) (one : (e ∩ D).card = 1) (outside : z ∉ D) : t ∈ D := by
      obtain ⟨x,hx⟩ := hit e D one
      have either : x = z ∨ x = t := by simpa [shape] using (mem_inter.mp hx).1
      rcases either with eqn | eqn
      · exact (outside (eqn ▸ (mem_inter.mp hx).2)).elim
      · exact eqn ▸ (mem_inter.mp hx).2
    have ta := partner A (ha e he) za
    have tb := partner B (hb e he) zb
    have tc := partner C (hc e he) zc
    have through (q) (hq : q ∈ F) : t ∈ q := by
      obtain ⟨x,xq,twice⟩ := majority_hit (pair q hq) (hit _ _ (ha q hq)) (hit _ _ (hb q hq)) (hit _ _ (hc q hq))
      have same : x = t := by
        rcases twice with h | h | h
        · exact card_le_one.mp ab x (mem_inter.mpr h) t (mem_inter.mpr ⟨ta,tb⟩)
        · exact card_le_one.mp ac x (mem_inter.mpr h) t (mem_inter.mpr ⟨ta,tc⟩)
        · exact card_le_one.mp bc x (mem_inter.mpr h) t (mem_inter.mpr ⟨tb,tc⟩)
      exact same ▸ xq
    have chooseLeaf (q : F) := pair_with_endpoint (pair q.val q.property) (through q.val q.property)
    choose leaf distinct rep using chooseLeaf
    have injective : Function.Injective leaf := by
      intro q s eqn
      apply Subtype.ext
      rw [rep q, rep s, eqn]
    have away (q : F) (D : Finset (Fin n)) (td : t ∈ D) (one : (q.val ∩ D).card = 1) :
        leaf q ∉ D := by
      intro ld
      have lq : leaf q ∈ q.val := by rw [rep q]; simp
      exact distinct q (card_le_one.mp one.le t (mem_inter.mpr ⟨through _ q.property,td⟩)
        (leaf q) (mem_inter.mpr ⟨lq,ld⟩))
    let f (q : F) : ↥((univ : Finset (Fin n)) \ (A ∪ B)) :=
      ⟨leaf q, mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim
        (away q A ta (ha _ q.property)) (away q B tb (hb _ q.property))⟩⟩
    have inj : Function.Injective f := fun _ _ h => injective (congrArg Subtype.val h)
    have small := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_coe] at small
    have allN := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
    simp only [card_univ,Fintype.card_fin] at allN
    have combined := card_union_add_card_inter A B
    omega
  · have unused (e) (he : e ∈ F) : z ∉ e := fun ze => used ⟨e,he,ze⟩
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨t,_,twice⟩ := majority_hit (pair e he) (hit _ _ (ha e he)) (hit _ _ (hb e he)) (hit _ _ (hc e he))
    rcases twice with h | h | h
    · have bound := augment_unused F A B C pair la lb lc ab ac bc ha hb hc za zb zc unused h.1 h.2
      omega
    · have cb : (C ∩ B).card ≤ 1 := by rwa [inter_comm]
      have bound := augment_unused F A C B pair la lc lb ac ab cb ha hc hb za zc zb unused h.1 h.2
      omega
    · have ba : (B ∩ A).card ≤ 1 := by rwa [inter_comm]
      have ca : (C ∩ A).card ≤ 1 := by rwa [inter_comm]
      have bound := augment_unused F B C A pair lb lc la bc ba ca hb hc ha zb zc za unused h.1 h.2
      omega

end W64.PairPalette
