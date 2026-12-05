import InjectiveStarLists

namespace W64.PairPalette

open Finset

/-- Colors available to a support after precoloring the heavy supports. -/
def supportList {n : ℕ} (H : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin n)
    (A : Finset (Fin n)) : Finset (Fin n) :=
  univ \ (H.filter (fun B => (A ∩ B).Nonempty)).image c

theorem not_mem_supportList_iff {n : ℕ} {H : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → Fin n} {A : Finset (Fin n)} {k : Fin n} :
    k ∉ supportList H c A ↔ ∃ B ∈ H, (A ∩ B).Nonempty ∧ c B = k := by
  classical
  simp only [supportList, mem_sdiff, mem_univ, true_and, not_not, mem_image, mem_filter]
  constructor
  · rintro ⟨B, ⟨hB, hit⟩, col⟩
    exact ⟨B, hB, hit, col⟩
  · rintro ⟨B, hB, hit, col⟩
    exact ⟨B, ⟨hB, hit⟩, col⟩

private theorem pair_hits_iff {n : ℕ} (u v : Fin n) (A : Finset (Fin n)) :
    (({u, v} : Finset (Fin n)) ∩ A).Nonempty ↔ u ∈ A ∨ v ∈ A := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hp, hA⟩ := mem_inter.mp hx
    rcases mem_insert.mp hp with h | h
    · exact Or.inl (h ▸ hA)
    · exact Or.inr ((mem_singleton.mp h) ▸ hA)
  · rintro (h | h)
    · exact ⟨u, mem_inter.mpr ⟨by simp, h⟩⟩
    · exact ⟨v, mem_inter.mpr ⟨by simp, h⟩⟩

theorem supportList_pair {n : ℕ} (H : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin n)
    (u v : Fin n) : supportList H c {u, v} = pairList H c u v := by
  classical
  ext k
  apply not_iff_not.mp
  rw [not_mem_supportList_iff]
  simp only [pairList, mem_sdiff, mem_univ, true_and, not_not, mem_union, mem_heavyColors_iff]
  constructor
  · rintro ⟨B, hB, hit, col⟩
    rcases (pair_hits_iff u v B).mp hit with h | h
    · exact Or.inl ⟨B, hB, h, col⟩
    · exact Or.inr ⟨B, hB, h, col⟩
  · rintro (⟨B, hB, hu, col⟩ | ⟨B, hB, hv, col⟩)
    · exact ⟨B, hB, (pair_hits_iff u v B).mpr (Or.inl hu), col⟩
    · exact ⟨B, hB, (pair_hits_iff u v B).mpr (Or.inr hv), col⟩

/-- Every palette color is available on at least one of the three edges of a triangle. -/
theorem triangle_lists_cover {n : ℕ} (P H : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin n)
    (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) {a b d : Fin n}
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (hab : {a,b} ∈ P) (hbd : {b,d} ∈ P) (had : {a,d} ∈ P) (k : Fin n) :
    k ∈ supportList H c {a,b} ∨ k ∈ supportList H c {b,d} ∨ k ∈ supportList H c {a,d} := by
  classical
  by_contra bad
  obtain ⟨A, hA, hitAB, cA⟩ := not_mem_supportList_iff.mp (fun h => bad (Or.inl h))
  obtain ⟨B, hB, hitBD, cB⟩ := not_mem_supportList_iff.mp (fun h => bad (Or.inr (Or.inl h)))
  obtain ⟨D, hD, hitAD, cD⟩ := not_mem_supportList_iff.mp (fun h => bad (Or.inr (Or.inr h)))
  have eqB : B = A := inj hB hA (cB.trans cA.symm)
  have eqD : D = A := inj hD hA (cD.trans cA.symm)
  rw [eqB] at hitBD
  rw [eqD] at hitAD
  have exclude (u v : Fin n) (ne : u ≠ v) (mem : {u,v} ∈ P) : ¬(u ∈ A ∧ v ∈ A) := by
    rintro ⟨hu, hv⟩
    have unequal : ({u,v} : Finset (Fin n)) ≠ A := by
      intro eq
      have count : A.card = 2 := (congrArg Finset.card eq.symm).trans (card_pair ne)
      have big := large A hA
      omega
    have cap := linear {u,v} (mem_union_left H mem) A (mem_union_right P hA) unequal
    exact ne (card_le_one.mp cap u (mem_inter.mpr ⟨by simp, hu⟩) v (mem_inter.mpr ⟨by simp, hv⟩))
  have x := (pair_hits_iff a b A).mp hitAB
  have y := (pair_hits_iff b d A).mp hitBD
  have z := (pair_hits_iff a d A).mp hitAD
  have p := exclude a b ab hab
  have q := exclude b d bd hbd
  have r := exclude a d ad had
  tauto

end W64.PairPalette
