import FormalConjectures.ErdosProblems.«661»
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Finite-field constraints for Erdős 661 research

This module bounds product-distance palettes over prime fields and transfers
the bound to the split squared-distance form. It also records algebraic lemmas
used to test proposed constructions. The real planar asymptotic theorem remains
an independent research target.
-/

open scoped BigOperators Pointwise

namespace Fleet661

section Fibers

variable {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

def verticalFiber (A : Finset (α × β)) (x : α) : Finset β :=
  Finset.univ.filter (fun y => (x, y) ∈ A)

omit [Fintype α] in
@[simp] lemma mem_verticalFiber (A : Finset (α × β)) (x : α) (y : β) :
    y ∈ verticalFiber A x ↔ (x, y) ∈ A := by
  simp [verticalFiber]

lemma verticalFiber_card (A : Finset (α × β)) (x : α) :
    (verticalFiber A x).card = (A.filter (fun z => z.1 = x)).card := by
  classical
  refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr ⟨(mem_verticalFiber A x y).mp hy, rfl⟩
  · intro y hy z hz heq
    exact congrArg Prod.snd heq
  · intro z hz
    obtain ⟨hzA, hzx⟩ := Finset.mem_filter.mp hz
    have hpair : (x, z.2) = z := Prod.ext hzx.symm rfl
    refine ⟨z.2, ?_, hpair⟩
    apply (mem_verticalFiber A x z.2).mpr
    rw [hpair]
    exact hzA

lemma sum_verticalFiber_card (A : Finset (α × β)) :
    (∑ x : α, (verticalFiber A x).card) = A.card := by
  classical
  calc
    (∑ x : α, (verticalFiber A x).card) =
        ∑ x : α, (A.filter (fun z => z.1 = x)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      exact verticalFiber_card A x
    _ = A.card := (Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := A) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

omit [Fintype α] [DecidableEq β] in
lemma exists_mem_fst_ne (A : Finset (α × β))
    (hA : Fintype.card β < A.card) (x : α) :
    ∃ a ∈ A, a.1 ≠ x := by
  classical
  by_contra h
  have hsub : A ⊆ ({x} ×ˢ (Finset.univ : Finset β)) := by
    intro a ha
    have hax : a.1 = x := by
      by_contra hne
      exact h ⟨a, ha, hne⟩
    simpa only [Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true] using hax
  have hcard : A.card ≤ Fintype.card β := by
    simpa using Finset.card_le_card hsub
  exact (not_le_of_gt hA) hcard

end Fibers

lemma scaled_difference_card_bound {p : ℕ} [Fact p.Prime]
    {s t D : Finset (ZMod p)} {c : ZMod p}
    (hc : c ≠ 0) (hs : s.Nonempty) (ht : t.Nonempty)
    (hD : D.card < p)
    (hmem : ∀ a ∈ s, ∀ b ∈ t, c * (a - b) ∈ D) :
    s.card + t.card ≤ D.card + 1 := by
  classical
  have hinj : Function.Injective (fun z : ZMod p => c * z) := by
    intro u v huv
    exact mul_left_cancel₀ hc huv
  have hsub : ((s + -t).image (fun z => c * z)) ⊆ D := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
    have hbt : -b ∈ t := Finset.mem_neg'.mp hb
    simpa only [sub_neg_eq_add] using hmem a ha (-b) hbt
  have hcard : (s + -t).card ≤ D.card :=
    (Finset.card_image_of_injective (s + -t) hinj).symm.trans_le
      (Finset.card_le_card hsub)
  have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hs ht.neg
  have hmin : min p (s.card + t.card - 1) ≤ D.card := by
    simpa only [Finset.card_neg] using hcd.trans hcard
  rcases min_le_iff.mp hmin with h | h
  · omega
  · omega

lemma sum_add_shift {α : Type*} [Fintype α] [AddGroup α]
    (f : α → ℕ) (t : α) :
    (∑ x : α, f (x + t)) = ∑ x : α, f x :=
  Fintype.sum_equiv (Equiv.addRight t) (fun x => f (x + t)) f (fun _ => rfl)

section PrimePalette

variable {p : ℕ} [Fact p.Prime]

def crossProducts (A B : Finset (ZMod p × ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ B).image (fun ab =>
    (ab.1.1 - ab.2.1) * (ab.1.2 - ab.2.2))

lemma mem_crossProducts {A B : Finset (ZMod p × ZMod p)}
    {a b : ZMod p × ZMod p} (ha : a ∈ A) (hb : b ∈ B) :
    (a.1 - b.1) * (a.2 - b.2) ∈ crossProducts A B := by
  exact Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

lemma crossProducts_comm (A B : Finset (ZMod p × ZMod p)) :
    crossProducts A B = crossProducts B A := by
  classical
  have hswap (X Y : Finset (ZMod p × ZMod p)) :
      crossProducts X Y ⊆ crossProducts Y X := by
    intro d hd
    obtain ⟨ab, hab, heq⟩ := Finset.mem_image.mp hd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hval :
        (ab.2.1 - ab.1.1) * (ab.2.2 - ab.1.2) = d := by
      calc
        (ab.2.1 - ab.1.1) * (ab.2.2 - ab.1.2) =
            (ab.1.1 - ab.2.1) * (ab.1.2 - ab.2.2) := by ring
        _ = d := heq
    exact Finset.mem_image.mpr
      ⟨(ab.2, ab.1), Finset.mem_product.mpr ⟨hb, ha⟩, hval⟩
  ext d
  exact ⟨fun hd => hswap A B hd, fun hd => hswap B A hd⟩

lemma verticalFiber_card_le_crossProducts
    (A B : Finset (ZMod p × ZMod p)) (hB : p < B.card)
    (x : ZMod p) :
    (verticalFiber A x).card ≤ (crossProducts A B).card := by
  classical
  obtain ⟨b, hb, hbx⟩ :=
    exists_mem_fst_ne B (by simpa only [ZMod.card] using hB) x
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

lemma distinct_verticalFiber_card_bound
    (A B : Finset (ZMod p × ZMod p))
    (hA : p < A.card) (hB : p < B.card)
    (hD : (crossProducts A B).card < p)
    (x y : ZMod p) (hxy : x ≠ y) :
    (verticalFiber A x).card + (verticalFiber B y).card ≤
      (crossProducts A B).card + 1 := by
  classical
  obtain hAx | hAx := (verticalFiber A x).eq_empty_or_nonempty
  · have hcap := verticalFiber_card_le_crossProducts B A hA y
    rw [crossProducts_comm B A] at hcap
    simpa only [hAx, Finset.card_empty, zero_add] using
      hcap.trans (Nat.le_succ _)
  · obtain hBy | hBy := (verticalFiber B y).eq_empty_or_nonempty
    · have hcap := verticalFiber_card_le_crossProducts A B hB x
      simpa only [hBy, Finset.card_empty, add_zero] using
        hcap.trans (Nat.le_succ _)
    · apply scaled_difference_card_bound
        (c := x - y) (sub_ne_zero.mpr hxy) hAx hBy hD
      intro u hu v hv
      exact mem_crossProducts ((mem_verticalFiber A x u).mp hu)
        ((mem_verticalFiber B y v).mp hv)

theorem prime_palette_card_bound
    (A B : Finset (ZMod p × ZMod p))
    (hA : p < A.card) (hB : p < B.card)
    (hD : (crossProducts A B).card < p) :
    A.card + B.card ≤ p * ((crossProducts A B).card + 1) := by
  classical
  have hne (x : ZMod p) : x ≠ x + 1 := by
    intro hx
    have hcancel : x + 0 = x + 1 := by
      rw [add_zero]
      exact hx
    exact zero_ne_one (add_left_cancel hcancel)
  have hsum :
      (∑ x : ZMod p,
        ((verticalFiber A x).card + (verticalFiber B (x + 1)).card)) ≤
        p * ((crossProducts A B).card + 1) := by
    calc
      (∑ x : ZMod p,
          ((verticalFiber A x).card + (verticalFiber B (x + 1)).card)) ≤
          ∑ _x : ZMod p, ((crossProducts A B).card + 1) := by
        apply Finset.sum_le_sum
        intro x hx
        exact distinct_verticalFiber_card_bound A B hA hB hD
          x (x + 1) (hne x)
      _ = p * ((crossProducts A B).card + 1) := by simp
  rw [Finset.sum_add_distrib] at hsum
  rw [sum_add_shift (fun x : ZMod p => (verticalFiber B x).card) 1] at hsum
  rw [sum_verticalFiber_card A, sum_verticalFiber_card B] at hsum
  exact hsum

end PrimePalette

end Fleet661

/-! ## The split squared-distance form -/

namespace Fleet661

open scoped BigOperators Pointwise

section SplitCoordinates

variable {p : ℕ} [Fact p.Prime]

def splitCoordinates (r : ZMod p) (a : ZMod p × ZMod p) :
    ZMod p × ZMod p :=
  (a.1 + r * a.2, a.1 - r * a.2)

def squaredDistancePalette (A B : Finset (ZMod p × ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ B).image (fun ab =>
    (ab.1.1 - ab.2.1) ^ 2 + (ab.1.2 - ab.2.2) ^ 2)

lemma two_ne_zero_of_prime_ne_two (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro hzero
  have hdiv : p ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  have hp : p.Prime := Fact.out
  exact hp2 (le_antisymm hle hp.two_le)

lemma splitCoordinates_injective (hp2 : p ≠ 2)
    (r : ZMod p) (hr : r ^ 2 = -1) :
    Function.Injective (splitCoordinates r) := by
  have htwo : (2 : ZMod p) ≠ 0 := two_ne_zero_of_prime_ne_two hp2
  have hr0 : r ≠ 0 := by
    intro hzero
    have hneg : (-1 : ZMod p) = 0 := by
      simpa [hzero] using hr.symm
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) hneg
  intro a b hab
  have hplus : a.1 + r * a.2 = b.1 + r * b.2 :=
    congrArg Prod.fst hab
  have hminus : a.1 - r * a.2 = b.1 - r * b.2 :=
    congrArg Prod.snd hab
  have hfst : (2 : ZMod p) * a.1 = 2 * b.1 := by
    linear_combination hplus + hminus
  have hsnd : (2 * r) * a.2 = (2 * r) * b.2 := by
    linear_combination hplus - hminus
  exact Prod.ext (mul_left_cancel₀ htwo hfst)
    (mul_left_cancel₀ (mul_ne_zero htwo hr0) hsnd)

lemma splitCoordinates_cross_product
    (r : ZMod p) (hr : r ^ 2 = -1) (a b : ZMod p × ZMod p) :
    ((splitCoordinates r a).1 - (splitCoordinates r b).1) *
        ((splitCoordinates r a).2 - (splitCoordinates r b).2) =
      (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
  dsimp only [splitCoordinates]
  calc
    (a.1 + r * a.2 - (b.1 + r * b.2)) *
        (a.1 - r * a.2 - (b.1 - r * b.2)) =
      (a.1 - b.1) ^ 2 - r ^ 2 * (a.2 - b.2) ^ 2 := by ring
    _ = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
      rw [hr]
      ring

lemma crossProducts_image_splitCoordinates
    (r : ZMod p) (hr : r ^ 2 = -1)
    (A B : Finset (ZMod p × ZMod p)) :
    crossProducts (A.image (splitCoordinates r)) (B.image (splitCoordinates r)) =
      squaredDistancePalette A B := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨a', b'⟩, hab, hval⟩ := Finset.mem_image.mp hd
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    exact Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
        (splitCoordinates_cross_product r hr a b).symm.trans hval⟩
  · intro hd
    obtain ⟨⟨a, b⟩, hab, hval⟩ := Finset.mem_image.mp hd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image.mpr
      ⟨(splitCoordinates r a, splitCoordinates r b),
        Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem (splitCoordinates r) ha,
            Finset.mem_image_of_mem (splitCoordinates r) hb⟩,
        (splitCoordinates_cross_product r hr a b).trans hval⟩

theorem prime_squaredDistancePalette_card_bound
    (hp2 : p ≠ 2) (r : ZMod p) (hr : r ^ 2 = -1)
    (A B : Finset (ZMod p × ZMod p))
    (hA : p < A.card) (hB : p < B.card)
    (hD : (squaredDistancePalette A B).card < p) :
    A.card + B.card ≤ p * ((squaredDistancePalette A B).card + 1) := by
  classical
  have hinj := splitCoordinates_injective hp2 r hr
  have hcardA : (A.image (splitCoordinates r)).card = A.card :=
    Finset.card_image_of_injective A hinj
  have hcardB : (B.image (splitCoordinates r)).card = B.card :=
    Finset.card_image_of_injective B hinj
  have hpalette := crossProducts_image_splitCoordinates r hr A B
  have hbound := prime_palette_card_bound
    (A.image (splitCoordinates r)) (B.image (splitCoordinates r))
    (by simpa only [hcardA] using hA)
    (by simpa only [hcardB] using hB)
    (by simpa only [hpalette] using hD)
  simpa only [hcardA, hcardB, hpalette] using hbound

end SplitCoordinates

end Fleet661

/-! ## The nonempty-set strengthening -/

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


namespace Fleet661

theorem prime_squaredDistancePalette_card_bound_nonempty
    {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (r : ZMod p) (hr : r ^ 2 = -1)
    (A B : Finset (ZMod p × ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hD : (squaredDistancePalette A B).card < p) :
    A.card + B.card ≤ p * ((squaredDistancePalette A B).card + 1) := by
  classical
  have hinj := splitCoordinates_injective hp2 r hr
  have hcardA : (A.image (splitCoordinates r)).card = A.card :=
    Finset.card_image_of_injective A hinj
  have hcardB : (B.image (splitCoordinates r)).card = B.card :=
    Finset.card_image_of_injective B hinj
  have hAi : (A.image (splitCoordinates r)).Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨splitCoordinates r a, Finset.mem_image_of_mem (splitCoordinates r) ha⟩
  have hBi : (B.image (splitCoordinates r)).Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨splitCoordinates r b, Finset.mem_image_of_mem (splitCoordinates r) hb⟩
  have hpalette := crossProducts_image_splitCoordinates r hr A B
  have hbound := prime_palette_card_bound_nonempty
    (A.image (splitCoordinates r)) (B.image (splitCoordinates r)) hAi hBi
    (by simpa only [hpalette] using hD)
  simpa only [hcardA, hcardB, hpalette] using hbound

end Fleet661

/-! ## Uniqueness of irrational square-root differences -/

namespace Fleet661

/-- A rational difference between two real numbers with rational squares
vanishes when the first number is irrational. -/
lemma irrational_rat_square_sub_eq_ratCast
    {x y : ℝ} {u v q : ℚ}
    (hx : Irrational x)
    (hxsq : x ^ 2 = (u : ℝ))
    (hysq : y ^ 2 = (v : ℝ))
    (hsub : x - y = (q : ℝ)) :
    q = 0 := by
  by_contra hq
  have htwoq : (2 : ℚ) * q ≠ 0 :=
    mul_ne_zero (by norm_num) hq
  have hirr := hx.mul_ratCast htwoq
  apply hirr.ne_rat (q ^ 2 + u - v)
  push_cast
  rw [← hsub]
  linear_combination hxsq - hysq

/-- A signed difference of square roots determines its ordered pair
of natural-number radicands whenever their product is not a square. -/
theorem nat_sqrt_sub_injective_of_not_isSquare_mul
    {a b c d : ℕ}
    (hns : ¬ IsSquare (a * b))
    (heq : Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ) =
      Real.sqrt (c : ℝ) - Real.sqrt (d : ℝ)) :
    a = c ∧ b = d := by
  have ha2 : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg a)
  have hb2 : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg b)
  have hc2 : Real.sqrt (c : ℝ) ^ 2 = (c : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg c)
  have hd2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg d)
  have hirr : Irrational (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by
    have h := (irrational_sqrt_natCast_iff (n := a * b)).mpr hns
    simpa only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)] using h
  let q : ℚ := ((a : ℚ) + b - c - d) / 2
  have hqcast : (q : ℝ) = ((a : ℝ) + b - c - d) / 2 := by
    simp [q]
  have hsqeq := congrArg (fun t : ℝ => t ^ 2) heq
  have hsub :
      Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) -
        Real.sqrt (c : ℝ) * Real.sqrt (d : ℝ) = (q : ℝ) := by
    nlinarith only [ha2, hb2, hc2, hd2, hsqeq, hqcast]
  have hab2 :
      (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) ^ 2 =
        (((a : ℚ) * b : ℚ) : ℝ) := by
    push_cast
    rw [mul_pow, ha2, hb2]
  have hcd2 :
      (Real.sqrt (c : ℝ) * Real.sqrt (d : ℝ)) ^ 2 =
        (((c : ℚ) * d : ℚ) : ℝ) := by
    push_cast
    rw [mul_pow, hc2, hd2]
  have hqzero : q = 0 :=
    irrational_rat_square_sub_eq_ratCast hirr hab2 hcd2 hsub
  have hproducts :
      Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) =
        Real.sqrt (c : ℝ) * Real.sqrt (d : ℝ) := by
    apply sub_eq_zero.mp
    simpa only [hqzero, Rat.cast_zero] using hsub
  have hsum_sq :
      (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ^ 2 =
        (Real.sqrt (c : ℝ) + Real.sqrt (d : ℝ)) ^ 2 := by
    linear_combination hsqeq + 4 * hproducts
  have hsum :
      Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) =
        Real.sqrt (c : ℝ) + Real.sqrt (d : ℝ) := by
    have h := congrArg Real.sqrt hsum_sq
    simpa only [
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (a : ℝ))
        (Real.sqrt_nonneg (b : ℝ))),
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (c : ℝ))
        (Real.sqrt_nonneg (d : ℝ)))] using h
  have hac : Real.sqrt (a : ℝ) = Real.sqrt (c : ℝ) := by
    linarith only [heq, hsum]
  have hbd : Real.sqrt (b : ℝ) = Real.sqrt (d : ℝ) := by
    linarith only [heq, hsum]
  constructor
  · have h := congrArg (fun t : ℝ => t ^ 2) hac
    rw [ha2, hc2] at h
    exact_mod_cast h
  · have h := congrArg (fun t : ℝ => t ^ 2) hbd
    rw [hb2, hd2] at h
    exact_mod_cast h

end Fleet661
