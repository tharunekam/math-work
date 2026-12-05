import FormalConjectures.ErdosProblems.«41»

namespace W57.Packing

private def triple (a b c : ℕ) : Multiset ℕ := c ::ₘ a ::ₘ {b}

private lemma supported {A : Set ℕ} {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    ∀ t ∈ triple a b c, t ∈ A := by
  intro t ht
  rcases (show t = c ∨ t = a ∨ t = b by simpa [triple] using ht) with
    rfl | rfl | rfl <;> assumption

def value (p : ℕ × ℕ × ℕ) : ℤ := (p.1 : ℤ) + p.2.1 - p.2.2

/-- Sorting the positive entries and excluding cancellation gives a unique signed representation. -/
theorem unique {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {a b c x y z : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hab : a ≤ b) (hxy : x ≤ y) (hca : c ≠ a) (hcb : c ≠ b)
    (hs : value (a,b,c) = value (x,y,z)) : a = x ∧ b = y ∧ c = z := by
  have hm : triple a b z = triple x y c :=
    hA _ _ (supported ha hb hz) (supported hx hy hc) (by simp [triple])
      (by simp [triple]) (by simp [triple]; dsimp [value] at hs; omega)
  have he : c = z := by
    have hmem : c ∈ triple a b z := hm.symm ▸ (by simp [triple] : c ∈ triple x y c)
    simp [triple, hca, hcb] at hmem
    exact hmem
  subst z
  have hp : (a ::ₘ {b} : Multiset ℕ) = x ::ₘ {y} := (Multiset.cons_inj_right c).mp hm
  have ha' : a = x ∨ a = y := by
    have hmem : a ∈ (x ::ₘ {y} : Multiset ℕ) := hp ▸ Multiset.mem_cons_self _ _
    simpa using hmem
  have hx' : x = a ∨ x = b := by
    have hmem : x ∈ (a ::ₘ {b} : Multiset ℕ) := hp.symm ▸ Multiset.mem_cons_self _ _
    simpa using hmem
  dsimp [value] at hs
  omega

/-- A reduced signed triple with nonnegative value lands outside the original set. -/
theorem avoids_set {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {a b c t : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b) (hs : value (a,b,c) = (t : ℤ)) : t ∉ A := by
  intro ht
  have hm : triple a b c = triple t c c :=
    hA _ _ (supported ha hb hc) (supported ht hc hc) (by simp [triple])
      (by simp [triple]) (by simp [triple]; dsimp [value] at hs; omega)
  have hp : (a ::ₘ {b} : Multiset ℕ) = t ::ₘ {c} := (Multiset.cons_inj_right c).mp hm
  have hmem : c ∈ (a ::ₘ {b} : Multiset ℕ) := hp.symm ▸ (by simp : c ∈ (t ::ₘ {c} : Multiset ℕ))
  simpa [hca, hcb] using hmem

/-- Windows and residue filters can be combined in W. Every value already in A
removes a slot, even when the signed triples are taken from overlapping blocks. -/
theorem window_holes {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    (T : Finset (ℕ × ℕ × ℕ)) (W F : Finset ℕ) (hF : ∀ n ∈ F, n ∈ A)
    (hT : ∀ p ∈ T, p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A ∧ p.1 ≤ p.2.1 ∧
      p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1)
    (hW : ∀ p ∈ T, ∃ n ∈ W, value p = (n : ℤ)) :
    T.card ≤ (W \ F).card := by
  classical
  let f (p : ℕ × ℕ × ℕ) := (value p).toNat
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨a,b,c⟩ hp
    obtain ⟨n, hn, hs⟩ := hW _ hp
    obtain ⟨ha,hb,hc,_,hca,hcb⟩ := hT _ hp
    have he : f (a,b,c) = n := by simp [f, hs]
    rw [he]
    exact Finset.mem_sdiff.mpr ⟨hn, fun hf => avoids_set hA ha hb hc hca hcb hs (hF _ hf)⟩
  · rintro ⟨a,b,c⟩ hp ⟨x,y,z⟩ hq he
    obtain ⟨n, _, hn⟩ := hW _ hp
    obtain ⟨m, _, hm⟩ := hW _ hq
    obtain ⟨ha,hb,hc,hab,hca,hcb⟩ := hT _ hp
    obtain ⟨hx,hy,hz,hxy,_,_⟩ := hT _ hq
    have hnm : n = m := by simpa [f, hn, hm] using he
    obtain ⟨rfl,rfl,rfl⟩ := unique hA ha hb hc hx hy hz hab hxy hca hcb
      (hn.trans ((congrArg Int.ofNat hnm).trans hm.symm))
    rfl

end W57.Packing

#print axioms W57.Packing.unique
#print axioms W57.Packing.avoids_set
#print axioms W57.Packing.window_holes
