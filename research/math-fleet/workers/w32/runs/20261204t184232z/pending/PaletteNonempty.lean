/-!
Append this snippet after the existing Fleet661 helper candidate.
Dependency blob: 5ccee37bcae84c28c7865f97a7560e7c6dd8215f.

This is an uncompiled candidate. It extends the existing greater-than-p theorem
to all nonempty sets. No official checker acceptance is asserted.
-/

namespace Fleet661

section PrimePaletteNonempty

variable {p : ℕ} [Fact p.Prime]

/-- A single point off the vertical fiber suffices for the fiber injection. -/
lemma verticalFiber_card_le_crossProducts_of_mem
    (A B : Finset (ZMod p × ZMod p)) (x : ZMod p)
    {b : ZMod p × ZMod p} (hb : b ∈ B) (hbx : b.1 ≠ x) :
    (verticalFiber A x).card ≤ (crossProducts A B).card := by
  classical
  have hc : x - b.1 ≠ 0 := sub_ne_zero.mpr hbx.symm
  have hinj : Function.Injective
      (fun y : ZMod p => (x - b.1) * (y - b.2)) := by
    intro y z hyz
    have hsub : y - b.2 = z - b.2 := mul_left_cancel₀ hc hyz
    simpa using hsub
  have hsubset :
      ((verticalFiber A x).image
        (fun y => (x - b.1) * (y - b.2))) ⊆ crossProducts A B := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    exact mem_crossProducts ((mem_verticalFiber A x y).mp hy) hb
  calc
    (verticalFiber A x).card =
        ((verticalFiber A x).image
          (fun y => (x - b.1) * (y - b.2))).card :=
      (Finset.card_image_of_injective (verticalFiber A x) hinj).symm
    _ ≤ (crossProducts A B).card := Finset.card_le_card hsubset

/--
An oversized fiber forces the other set onto its vertical line.
A weighted fiber sum avoids all subtraction by p - 1.
-/
lemma prime_palette_card_bound_of_large_fiber
    (A B : Finset (ZMod p × ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (c : ZMod p)
    (hc : (crossProducts A B).card < (verticalFiber A c).card) :
    A.card + B.card ≤ p * ((crossProducts A B).card + 1) := by
  classical
  have hfiber_le (X : Finset (ZMod p × ZMod p)) (x : ZMod p) :
      (verticalFiber X x).card ≤ p := by
    have h := Finset.card_le_card
      (show verticalFiber X x ⊆ (Finset.univ : Finset (ZMod p)) from
        Finset.subset_univ _)
    simpa only [Finset.card_univ, ZMod.card] using h
  have hBcol : ∀ b ∈ B, b.1 = c := by
    intro b hb
    by_contra hbc
    have hcap := verticalFiber_card_le_crossProducts_of_mem A B c hb hbc
    exact (not_le_of_gt hc) hcap
  have hBfiber : (verticalFiber B c).card = B.card := by
    rw [verticalFiber_card]
    congr 1
    exact Finset.filter_eq_self.mpr hBcol
  have hk : 1 ≤ (crossProducts A B).card := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hnonempty : (crossProducts A B).Nonempty :=
      ⟨(a.1 - b.1) * (a.2 - b.2), mem_crossProducts ha hb⟩
    have hpos := Finset.card_pos.mpr hnonempty
    omega
  by_cases hAcol : ∀ a ∈ A, a.1 = c
  · have hAfiber : (verticalFiber A c).card = A.card := by
      rw [verticalFiber_card]
      congr 1
      exact Finset.filter_eq_self.mpr hAcol
    have hAprime : A.card ≤ p := by
      rw [← hAfiber]
      exact hfiber_le A c
    have hBprime : B.card ≤ p := by
      rw [← hBfiber]
      exact hfiber_le B c
    calc
      A.card + B.card ≤ p + p := Nat.add_le_add hAprime hBprime
      _ = p * 2 := by omega
      _ ≤ p * ((crossProducts A B).card + 1) :=
        Nat.mul_le_mul_left p (by omega)
  · push_neg at hAcol
    obtain ⟨a, ha, hac⟩ := hAcol
    have hBcap : B.card ≤ (crossProducts A B).card := by
      have h := verticalFiber_card_le_crossProducts_of_mem B A c ha hac
      rw [crossProducts_comm B A, hBfiber] at h
      exact h
    obtain ⟨b, hb⟩ := hB
    have hlocal (x : ZMod p) :
        (verticalFiber A x).card + (if x = c then B.card else 0) ≤
          (crossProducts A B).card + (if x = c then p else 0) := by
      by_cases hxc : x = c
      · subst x
        simpa [Nat.add_comm] using
          (Nat.add_le_add (hfiber_le A c) hBcap)
      · have hbx : b.1 ≠ x := by
          intro h
          exact hxc (h.symm.trans (hBcol b hb))
        have hcap := verticalFiber_card_le_crossProducts_of_mem A B x hb hbx
        simpa only [if_neg hxc, add_zero] using hcap
    have hsum :
        (∑ x : ZMod p,
          ((verticalFiber A x).card + (if x = c then B.card else 0))) ≤
        ∑ x : ZMod p,
          ((crossProducts A B).card + (if x = c then p else 0)) := by
      exact Finset.sum_le_sum (fun x _ => hlocal x)
    simpa [Finset.sum_add_distrib, sum_verticalFiber_card,
      Nat.mul_add] using hsum

/--
If the right set has at most p points, the desired inequality follows from
fiber injections alone. In this case no proper-palette hypothesis is needed.
-/
lemma prime_palette_card_bound_of_small_right
    (A B : Finset (ZMod p × ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) (hsmall : B.card ≤ p) :
    A.card + B.card ≤ p * ((crossProducts A B).card + 1) := by
  classical
  by_cases hcap :
      ∀ x : ZMod p, (verticalFiber A x).card ≤ (crossProducts A B).card
  · have hsum : A.card ≤ p * (crossProducts A B).card := by
      calc
        A.card = ∑ x : ZMod p, (verticalFiber A x).card :=
          (sum_verticalFiber_card A).symm
        _ ≤ ∑ _x : ZMod p, (crossProducts A B).card := by
          apply Finset.sum_le_sum
          intro x hx
          exact hcap x
        _ = p * (crossProducts A B).card := by simp
    calc
      A.card + B.card ≤ p * (crossProducts A B).card + p :=
        Nat.add_le_add hsum hsmall
      _ = p * ((crossProducts A B).card + 1) := by simp [Nat.mul_add]
  · obtain ⟨c, hc⟩ := not_forall.mp hcap
    exact prime_palette_card_bound_of_large_fiber A B hA hB c (by omega)

/-- The product-distance palette bound for all nonempty prime-field sets. -/
theorem prime_palette_card_bound_nonempty
    (A B : Finset (ZMod p × ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hD : (crossProducts A B).card < p) :
    A.card + B.card ≤ p * ((crossProducts A B).card + 1) := by
  classical
  by_cases hAlarge : p < A.card
  · by_cases hBlarge : p < B.card
    · exact prime_palette_card_bound A B hAlarge hBlarge hD
    · exact prime_palette_card_bound_of_small_right A B hA hB (by omega)
  · calc
      A.card + B.card = B.card + A.card := Nat.add_comm _ _
      _ ≤ p * ((crossProducts B A).card + 1) :=
        prime_palette_card_bound_of_small_right B A hB hA (by omega)
      _ = p * ((crossProducts A B).card + 1) := by
        rw [crossProducts_comm B A]

end PrimePaletteNonempty

end Fleet661
