import Mathlib

/-! Finite counting for prefix/suffix weight profiles modulo a positive integer.
The two endpoints of a directional edge have the same prefix and suffix
weights, as its own bit is omitted. -/

namespace MathFleet.W58.OrderedModular

variable {q : ℕ} [NeZero q]

/-- The allowed prefix residues when the sum of prefix and suffix is `h`. -/
noncomputable def weightSlice (g : ZMod q → ZMod q → Prop) (h : ZMod q) :
    Finset (ZMod q) := by
  classical
  exact Finset.univ.filter fun a => g a (h - a)

@[simp] theorem mem_weightSlice (g : ZMod q → ZMod q → Prop) (h a : ZMod q) :
    a ∈ weightSlice g h ↔ g a (h - a) := by
  classical
  simp [weightSlice]

private theorem overlap (U V : Finset (ZMod q)) (h : q < U.card + V.card) :
    ∃ a, a ∈ U ∧ a ∈ V := by
  classical
  by_contra hn
  have hd : Disjoint U V := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact hn ⟨a, ha, hb⟩)
  have hc := Finset.card_union_of_disjoint hd
  have hu : (U ∪ V).card ≤ q := by
    simpa using Finset.card_le_card (Finset.subset_univ (U ∪ V))
  omega

/-- An overfull consecutive pair contains both an unshifted common residue
and a pair with the second residue one larger. The witnesses may differ. -/
theorem active_both_ways (U V : Finset (ZMod q)) (h : q < U.card + V.card) :
    (∃ a, a ∈ U ∧ a ∈ V) ∧ (∃ b, b ∈ U ∧ b + 1 ∈ V) := by
  classical
  refine ⟨overlap U V h, ?_⟩
  let advance : ZMod q → ZMod q := fun a => a + 1
  have hinj : Function.Injective advance := fun _ _ he => add_right_cancel he
  have hshift : q < (U.image advance).card + V.card := by
    rwa [Finset.card_image_of_injective U hinj]
  obtain ⟨v, hv, hv'⟩ := overlap (U.image advance) V hshift
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨b, hb, hv'⟩

/-- A binary block is specified by its positions carrying one. -/
abbrev Block (n : ℕ) := {S : Finset ℕ // S ⊆ Finset.range n}

def residue {n : ℕ} (s : Block n) : ZMod q := (s.val.card : ZMod q)

theorem realizes_residue (n : ℕ) (hn : q - 1 ≤ n) (a : ZMod q) :
    ∃ s : Block n, residue s = a := by
  have ha := ZMod.val_lt a
  have hsub : Finset.range a.val ⊆ Finset.range n := by
    intro t ht
    rw [Finset.mem_range] at ht ⊢
    omega
  refine ⟨⟨Finset.range a.val, hsub⟩, ?_⟩
  simpa [residue] using ZMod.natCast_zmod_val a

/-- Binary blocks of lengths `left`, `middle`, `right` surround two axes.
If their consecutive slice sizes are both overfull at the same total
residue, there is a vertex assignment on these blocks with all four sides
of the corresponding coordinate face present. -/
theorem square_of_separated_overfull
    (g k : ZMod q → ZMod q → Prop) (h : ZMod q)
    (left middle right : ℕ)
    (hl : q - 1 ≤ left) (hm : q - 1 ≤ middle) (hr : q - 1 ≤ right)
    (hg : q < (weightSlice g h).card + (weightSlice g (h + 1)).card)
    (hk : q < (weightSlice k h).card + (weightSlice k (h + 1)).card) :
    ∃ (p : Block left) (v : Block middle) (s : Block right),
      g (residue p) (residue v + residue s) ∧
      g (residue p) (residue v + residue s + 1) ∧
      k (residue p + residue v) (residue s) ∧
      k (residue p + residue v + 1) (residue s) := by
  obtain ⟨a, ha, ha'⟩ := (active_both_ways _ _ hg).1
  obtain ⟨b, hb, hb'⟩ := (active_both_ways _ _ hk).2
  obtain ⟨p, hp⟩ := realizes_residue left hl a
  obtain ⟨v, hv⟩ := realizes_residue middle hm (b - a)
  obtain ⟨s, hs⟩ := realizes_residue right hr (h - b)
  refine ⟨p, v, s, ?_⟩
  rw [hp, hv, hs]
  have hsum : b - a + (h - b) = h - a := by abel
  have hnext : h - a + 1 = h + 1 - a := by abel
  have hleft : a + (b - a) = b := by abel
  have hright : h + 1 - (b + 1) = h - b := by abel
  rw [hsum, hnext, hleft]
  exact ⟨(mem_weightSlice _ _ _).mp ha, (mem_weightSlice _ _ _).mp ha',
    (mem_weightSlice _ _ _).mp hb, hright ▸ (mem_weightSlice _ _ _).mp hb'⟩

/-- If no two exceptional axes are separated by three blocks long enough
to represent all residues, there are at most three modulus lengths of them. -/
theorem exceptional_card_le (n q : ℕ) (hq : 0 < q) (bad : Finset ℕ)
    (hs : bad ⊆ Finset.range n)
    (hsep : ∀ i ∈ bad, ∀ j ∈ bad, i < j → q - 1 ≤ i →
      q - 1 ≤ j - i - 1 → q - 1 ≤ n - j - 1 → False) :
    bad.card ≤ 3 * q := by
  classical
  let inner := bad.filter (fun i => q ≤ i ∧ i + q ≤ n)
  have hinterval : ∃ a : ℕ, ∀ x ∈ inner, a ≤ x ∧ x < a + q := by
    by_cases hi : inner.Nonempty
    · let a := inner.min' hi
      have ha : a ∈ inner := inner.min'_mem hi
      obtain ⟨haBad, haL, _⟩ := Finset.mem_filter.mp ha
      refine ⟨a, ?_⟩
      intro x hx
      obtain ⟨hxBad, _, hxR⟩ := Finset.mem_filter.mp hx
      have hax : a ≤ x := inner.min'_le x hx
      refine ⟨hax, ?_⟩
      by_contra hn
      exact hsep a haBad x hxBad (by omega) (by omega) (by omega) (by omega)
    · exact ⟨0, fun x hx => (hi ⟨x, hx⟩).elim⟩
  obtain ⟨a, ha⟩ := hinterval
  have hcover : bad ⊆ (Finset.range q ∪ Finset.Ico (n - q) n) ∪
      Finset.Ico a (a + q) := by
    intro x hx
    have hxn := Finset.mem_range.mp (hs hx)
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    by_cases hxl : x < q
    · exact Or.inl (Or.inl hxl)
    by_cases hxr : x + q ≤ n
    · exact Or.inr (ha x (Finset.mem_filter.mpr ⟨hx, by omega, hxr⟩))
    · exact Or.inl (Or.inr ⟨by omega, hxn⟩)
  have hcount := Finset.card_le_card hcover
  have houter := Finset.card_union_le
    (Finset.range q ∪ Finset.Ico (n - q) n) (Finset.Ico a (a + q))
  have hbound := Finset.card_union_le (Finset.range q) (Finset.Ico (n - q) n)
  simp only [Finset.card_range, Nat.card_Ico] at houter hbound
  omega

/-- For square-free prefix/suffix modular rows the sum of the two consecutive
profile sizes at any total residue is at most `n*q + 3*q²`. -/
theorem consecutive_budget (n : ℕ) (g : ℕ → ZMod q → ZMod q → Prop)
    (hfree : ∀ i j : ℕ, i < j → j < n →
      ¬ ∃ (p : Block i) (v : Block (j-i-1)) (s : Block (n-j-1)),
        g i (residue p) (residue v + residue s) ∧
        g i (residue p) (residue v + residue s + 1) ∧
        g j (residue p + residue v) (residue s) ∧
        g j (residue p + residue v + 1) (residue s))
    (h : ZMod q) :
    (∑ i ∈ Finset.range n,
      ((weightSlice (g i) h).card + (weightSlice (g i) (h + 1)).card)) ≤
      n * q + (3 * q) * q := by
  classical
  let score (i : ℕ) := (weightSlice (g i) h).card + (weightSlice (g i) (h+1)).card
  let bad := (Finset.range n).filter (fun i => q < score i)
  have hsub : bad ⊆ Finset.range n := Finset.filter_subset _ _
  have hcard : bad.card ≤ 3 * q := by
    apply exceptional_card_le n q (Nat.pos_of_ne_zero (NeZero.ne q)) bad hsub
    intro i hi j hj hij hl hm hr
    exact hfree i j hij (Finset.mem_range.mp (hsub hj))
      (square_of_separated_overfull (g i) (g j) h i (j-i-1) (n-j-1)
        hl hm hr (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have one_slice (i : ℕ) (t : ZMod q) : (weightSlice (g i) t).card ≤ q := by
    simpa using Finset.card_le_card (Finset.subset_univ (weightSlice (g i) t))
  have hfilter : (Finset.range n).filter (fun i => i ∈ bad) = bad := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hi => ⟨hsub hi, hi⟩⟩
  change (∑ i ∈ Finset.range n, score i) ≤ _
  calc
    (∑ i ∈ Finset.range n, score i) ≤
        ∑ i ∈ Finset.range n, (q + if i ∈ bad then q else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hb : i ∈ bad
      · simp only [if_pos hb]
        exact Nat.add_le_add (one_slice i h) (one_slice i (h+1))
      · have hsmall : score i ≤ q := by
          by_contra hn
          exact hb (Finset.mem_filter.mpr ⟨hi, by omega⟩)
        simpa [hb] using hsmall
    _ = n * q + bad.card * q := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
      simp
    _ ≤ n * q + (3 * q) * q :=
      Nat.add_le_add_left (Nat.mul_le_mul_right q hcard) _

#print axioms MathFleet.W58.OrderedModular.active_both_ways
#print axioms MathFleet.W58.OrderedModular.square_of_separated_overfull
#print axioms MathFleet.W58.OrderedModular.exceptional_card_le
#print axioms MathFleet.W58.OrderedModular.consecutive_budget

end MathFleet.W58.OrderedModular
