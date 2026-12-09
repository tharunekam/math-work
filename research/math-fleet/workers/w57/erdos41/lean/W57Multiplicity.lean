import W57Difference

namespace W57.Multiplicity

open Erdos41Difference

/-- The first piece of a split from the left cannot equal the first piece
of a split from the right.  Such a coincidence would give w + t = u + v. -/
private theorem cross_ne {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {u v w t : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (ht : t ∈ A)
    (huw : u < w) (hwv : w < v) (htv : t < v) : w - u ≠ v - t := by
  intro h
  let P : Multiset ℕ := w ::ₘ t ::ₘ {u}
  let Q : Multiset ℕ := u ::ₘ v ::ₘ {u}
  have he : P = Q := hA P Q (by
    intro x hx
    simp only [P, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (by
    intro x hx
    simp only [Q, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
    (by simp [P]) (by simp [Q]) (by simp [P, Q]; omega)
  have hwQ : w ∈ Q := by rw [← he]; simp [P]
  simp only [Q, Multiset.mem_cons, Multiset.mem_singleton] at hwQ
  omega

/-- For each fixed chord (u,v), its length has precisely two ordered
decompositions into positive differences per intervening member of A.
I and S enumerate the two finite sets appearing in the identity. -/
theorem ordered_split_count {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (I : Finset ℕ) (S : Finset (ℕ × ℕ))
    (hI : ∀ w, w ∈ I ↔ w ∈ A ∧ u < w ∧ w < v)
    (hS : ∀ p q, (p,q) ∈ S ↔ p ∈ PositiveDifferences A ∧
      q ∈ PositiveDifferences A ∧ p + q = v - u) :
    S.card = 2 * I.card := by
  classical
  let left (w : ℕ) := (w - u, v - w)
  let right (w : ℕ) := (v - w, w - u)
  have hset : S = I.image left ∪ I.image right := by
    ext ⟨p,q⟩
    rw [Finset.mem_union, hS, splits_of_difference_iff hA hu hv huv]
    constructor
    · rintro ⟨w, hw, huw, hwv, h | h⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨w, (hI w).mpr ⟨hw,huw,hwv⟩,
          Prod.ext h.1.symm h.2.symm⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨w, (hI w).mpr ⟨hw,huw,hwv⟩,
          Prod.ext h.2.symm h.1.symm⟩)
    · rintro (h | h)
      · obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h
        obtain ⟨ha, hl, hr⟩ := (hI w).mp hw
        exact ⟨w,ha,hl,hr,Or.inl ⟨(congrArg Prod.fst he).symm,
          (congrArg Prod.snd he).symm⟩⟩
      · obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h
        obtain ⟨ha, hl, hr⟩ := (hI w).mp hw
        exact ⟨w,ha,hl,hr,Or.inr ⟨(congrArg Prod.snd he).symm,
          (congrArg Prod.fst he).symm⟩⟩
  have hdisj : Disjoint (I.image left) (I.image right) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp ht
    obtain ⟨hwa, huw, hwv⟩ := (hI w).mp hw
    obtain ⟨hta, _, htv⟩ := (hI t).mp ht
    exact cross_ne hA hu hv hwa hta huw hwv htv (congrArg Prod.fst he).symm
  have hinjL : Set.InjOn left (↑I : Set ℕ) := by
    intro w hw t ht he
    have hw' := ((hI w).mp hw).2.1
    have ht' := ((hI t).mp ht).2.1
    have he' : w - u = t - u := congrArg Prod.fst he
    omega
  have hinjR : Set.InjOn right (↑I : Set ℕ) := by
    intro w hw t ht he
    have hw' := ((hI w).mp hw).2.1
    have ht' := ((hI t).mp ht).2.1
    have he' : w - u = t - u := congrArg Prod.snd he
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinjL, Finset.card_image_of_injOn hinjR]
  omega

end W57.Multiplicity

#print axioms W57.Multiplicity.ordered_split_count
