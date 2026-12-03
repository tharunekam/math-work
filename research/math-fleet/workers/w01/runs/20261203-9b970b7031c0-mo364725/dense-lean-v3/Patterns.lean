import Stopping

namespace W01MO364725.DenseThree

/-- Charging different labels to distinct unordered pairs gives a tree-size lower
bound. A third label gives one more pair. -/
theorem label_pairs {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {W : Finset ι} (f : ι → α) (P : Finset (Finset ι))
    (hP : ∀ x ∈ W, ∀ y ∈ W, f x ≠ f y → {x, y} ∈ P)
    {a b : ι} (ha : a ∈ W) (hb : b ∈ W) (hab : f a ≠ f b) :
    W.card - 1 ≤ P.card ∧
    ((∃ c ∈ W, f c ≠ f a ∧ f c ≠ f b) → W.card ≤ P.card) := by
  classical
  let g (x : ι) : Finset ι := if f x = f a then {x,b} else {x,a}
  have hab' : a ≠ b := fun h => hab (congrArg f h)
  have hmaps : Set.MapsTo g (W.erase a) P := by
    intro x hx
    have hxw := Finset.mem_of_mem_erase hx
    by_cases he : f x = f a
    · simpa [g, he] using hP x hxw b hb (fun h => hab (he.symm.trans h))
    · simpa [g, he] using hP x hxw a ha he
  have hcross {x y : ι} (hya : y ≠ a) (hxa : x ≠ a) (eq : ({x,b} : Finset ι) = {y,a}) :
      False := by
    have h : a ∈ ({x,b} : Finset ι) := eq ▸ (by simp)
    simp [hxa.symm, hab'] at h
  have hinj : Set.InjOn g (W.erase a) := by
    intro x hx y hy eq
    have hxa := Finset.ne_of_mem_erase hx
    have hya := Finset.ne_of_mem_erase hy
    by_cases ex : f x = f a <;> by_cases ey : f y = f a
    · have hxb : x ≠ b := fun h => hab (ex ▸ congrArg f h)
      have hmem : x ∈ g y := eq ▸ (show x ∈ g x by simp [g, ex])
      simpa [g, ey, hxb] using hmem
    · exact (hcross hya hxa (by simpa [g, ex, ey] using eq)).elim
    · exact (hcross hxa hya (by simpa [g, ex, ey] using eq.symm)).elim
    · have hmem : x ∈ g y := eq ▸ (show x ∈ g x by simp [g, ex])
      simpa [g, ey, hxa] using hmem
  have hsize := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_erase_of_mem ha] at hsize
  refine ⟨hsize, ?_⟩
  rintro ⟨c, hc, hca, hcb⟩
  have habs : ({b,c} : Finset ι) ∈ P := hP b hb c hc hcb.symm
  have hba := hab'.symm
  have hca' : c ≠ a := fun h => hca (congrArg f h)
  have hcb' : c ≠ b := fun h => hcb (congrArg f h)
  have hmaps' : Set.MapsTo g (W.erase a) (P.erase {b,c}) := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, hmaps hx⟩
    intro eq
    by_cases ex : f x = f a
    · have hmem : c ∈ g x := eq ▸ (by simp)
      have hcx : c = x := by simpa [g, ex, hcb'] using hmem
      exact hca ((congrArg f hcx).trans ex)
    · have hmem : a ∈ ({b,c} : Finset ι) := eq ▸ (show a ∈ g x by simp [g, ex])
      simp [hab', hca'.symm] at hmem
  have hh := Finset.card_le_card_of_injOn g hmaps' hinj
  rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem habs] at hh
  have hpos := Finset.card_pos.mpr (show P.Nonempty from ⟨_, habs⟩)
  omega

/-- A family of patterns costs three per outside vertex when a common marked
coordinate is forbidden. Every pattern has size at least two. Each minimum
pattern takes its two coordinates from the same fixed three-coordinate set. -/
theorem pattern_cost {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (W : Finset ι) (F : ι → Finset α) (Q : Finset α) (P : Finset (Finset ι))
    (hW : W.Nonempty) (hQ : Q.card ≤ 3)
    (hmin : ∀ w ∈ W, 2 ≤ (F w).card)
    (hsmall : ∀ w ∈ W, (F w).card = 2 → F w ⊆ Q)
    (hnotall : ∀ x ∈ Q, ¬ ∀ w ∈ W, x ∈ F w)
    (hP : ∀ x ∈ W, ∀ y ∈ W, F x ≠ F y → {x,y} ∈ P) :
    3 * W.card ≤ (∑ w ∈ W, (F w).card) + P.card := by
  classical
  obtain ⟨a, ha⟩ := hW
  have hsum : 2 * W.card ≤ ∑ w ∈ W, (F w).card := by
    simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using Finset.sum_le_sum hmin
  by_cases hvar : ∃ b ∈ W, F a ≠ F b
  · obtain ⟨b, hb, hab⟩ := hvar
    obtain ⟨hbase, hthird⟩ := label_pairs F P hP ha hb hab
    by_cases hbig : ∃ w ∈ W, 2 < (F w).card
    · obtain ⟨w, hw, hlarge⟩ := hbig
      have hrest : 2 * (W.erase w).card ≤ ∑ x ∈ W.erase w, (F x).card := by
        simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using
          Finset.sum_le_sum (s := W.erase w) (fun x hx => hmin x (Finset.mem_of_mem_erase hx))
      rw [Finset.card_erase_of_mem hw] at hrest
      have heq := Finset.sum_erase_add W (fun x => (F x).card) hw
      omega
    · push Not at hbig
      have hc (w : ι) (hw : w ∈ W) : (F w).card = 2 := Nat.le_antisymm (hbig w hw) (hmin w hw)
      have hun : F a ∪ F b ⊆ Q := Finset.union_subset (hsmall a ha (hc a ha)) (hsmall b hb (hc b hb))
      have hi := Finset.card_union_add_card_inter (F a) (F b)
      have huk := (Finset.card_le_card hun).trans hQ
      rw [hc a ha, hc b hb] at hi
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (F a ∩ F b).card by omega)
      have hqa := (Finset.mem_inter.mp hq).1
      have hqb := (Finset.mem_inter.mp hq).2
      have h := hnotall q (hsmall a ha (hc a ha) hqa)
      push Not at h
      obtain ⟨c, hc', hqc⟩ := h
      have hp := hthird ⟨c, hc', fun eq => hqc (eq ▸ hqa), fun eq => hqc (eq ▸ hqb)⟩
      omega
  · push Not at hvar
    have hthree (w : ι) (hw : w ∈ W) : 3 ≤ (F w).card := by
      by_contra hh
      have hm := hmin w hw
      have h2 : (F w).card = 2 := by omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (F w).card by omega)
      apply hnotall q (hsmall w hw h2 hq)
      intro v hv
      rwa [←hvar v hv, hvar w hw]
    have hs : 3 * W.card ≤ ∑ w ∈ W, (F w).card := by
      simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using Finset.sum_le_sum hthree
    omega

end W01MO364725.DenseThree
