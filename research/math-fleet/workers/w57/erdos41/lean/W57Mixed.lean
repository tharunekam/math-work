import FormalConjectures.ErdosProblems.«41»

namespace W57

private def triple (x y z : ℕ) : Multiset ℕ :=
  x ::ₘ y ::ₘ z ::ₘ 0

private lemma triple_supported {A : Set ℕ} {x y z : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    ∀ t ∈ triple x y z, t ∈ A := by
  intro t ht
  have hm : t = x ∨ t = y ∨ t = z := by simpa [triple] using ht
  rcases hm with rfl | rfl | rfl <;> assumption

theorem sorted_triple_unique {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {a b c x y z : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hs : a + b + c = x + y + z) : a = x ∧ b = y ∧ c = z := by
  have he : triple a b c = triple x y z :=
    hA _ _ (triple_supported ha hb hc) (triple_supported hx hy hz)
      (by simp [triple]) (by simp [triple]) (by simpa [triple, Nat.add_assoc] using hs)
  have hmem (t : ℕ) (ht : t ∈ triple a b c) : t = x ∨ t = y ∨ t = z := by
    rw [he] at ht
    simpa [triple] using ht
  have ha' := hmem a (by simp [triple])
  have hb' := hmem b (by simp [triple])
  have hc' := hmem c (by simp [triple])
  omega

/-- Sums from three strictly ordered blocks of a B₃ set are all distinct. -/
theorem mixed_sum_card {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    (X Y Z S : Finset ℕ)
    (hX : ∀ x ∈ X, x ∈ A) (hY : ∀ y ∈ Y, y ∈ A) (hZ : ∀ z ∈ Z, z ∈ A)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y) (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, y < z)
    (hS : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z ∈ S) :
    X.card * Y.card * Z.card ≤ S.card := by
  let f (p : ↥X × ↥Y × ↥Z) : ↥S :=
    ⟨p.1.val + p.2.1.val + p.2.2.val,
      hS _ p.1.property _ p.2.1.property _ p.2.2.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ he
    have hs : a + b + c = x + y + z := congrArg Subtype.val he
    obtain ⟨rfl, rfl, rfl⟩ := sorted_triple_unique hA
      (hX _ ha) (hY _ hb) (hZ _ hc) (hX _ hx) (hY _ hy) (hZ _ hz)
      (hXY _ ha _ hb) (hYZ _ hb _ hc) (hXY _ hx _ hy) (hYZ _ hy _ hz) hs
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, Nat.mul_assoc] using
    Fintype.card_le_of_injective f hinj

/-- The product of the populations of three disjoint ordered intervals is
at most the total of their widths plus one. -/
theorem mixed_interval_count {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    (X Y Z : Finset ℕ) {a b c d e f : ℕ}
    (hX : ∀ x ∈ X, x ∈ A ∧ a ≤ x ∧ x ≤ b)
    (hY : ∀ y ∈ Y, y ∈ A ∧ c ≤ y ∧ y ≤ d)
    (hZ : ∀ z ∈ Z, z ∈ A ∧ e ≤ z ∧ z ≤ f)
    (hbc : b < c) (hde : d < e) :
    X.card * Y.card * Z.card ≤ (b - a) + (d - c) + (f - e) + 1 := by
  have hm := mixed_sum_card hA X Y Z (Finset.Icc (a + c + e) (b + d + f))
    (fun x hx => (hX x hx).1) (fun y hy => (hY y hy).1) (fun z hz => (hZ z hz).1)
    (fun x hx y hy => lt_of_le_of_lt (hX x hx).2.2 (lt_of_lt_of_le hbc (hY y hy).2.1))
    (fun y hy z hz => lt_of_le_of_lt (hY y hy).2.2 (lt_of_lt_of_le hde (hZ z hz).2.1))
    (fun x hx y hy z hz => Finset.mem_Icc.mpr
      ⟨Nat.add_le_add (Nat.add_le_add (hX x hx).2.1 (hY y hy).2.1) (hZ z hz).2.1,
       Nat.add_le_add (Nat.add_le_add (hX x hx).2.2 (hY y hy).2.2) (hZ z hz).2.2⟩)
  rw [Nat.card_Icc] at hm
  omega

end W57

#print axioms W57.sorted_triple_unique
#print axioms W57.mixed_sum_card
#print axioms W57.mixed_interval_count
