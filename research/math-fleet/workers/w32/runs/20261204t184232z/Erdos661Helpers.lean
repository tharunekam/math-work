import FormalConjectures.ErdosProblems.«661»
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

omit [Fintype α] in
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

/- ## The split squared-distance form -/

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

/- ## The nonempty-set strengthening -/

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
  · push Not at hAcol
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

/- ## Uniqueness of irrational square-root differences -/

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

namespace Fleet661

/-- A shifted squared-distance function takes each value at most twice. -/
theorem card_le_two_mul_card_image_shifted_square
    (S : Finset ℝ) (u v : ℝ) :
    S.card ≤ 2 * (S.image (fun x => u ^ 2 + (x - v) ^ 2)).card := by
  classical
  refine Finset.card_le_mul_card_image S 2 ?_
  intro b hb
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
  have hsubset :
      S.filter (fun x => u ^ 2 + (x - v) ^ 2 = b) ⊆
        ({a, 2 * v - a} : Finset ℝ) := by
    intro x hx
    have hxvalue : u ^ 2 + (x - v) ^ 2 = b :=
      (Finset.mem_filter.mp hx).2
    have hfactor : (x - a) * (x + a - 2 * v) = 0 := by
      linear_combination hxvalue - ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hfactor with hleft | hright
    · exact Or.inl (sub_eq_zero.mp hleft)
    · right
      linarith only [hright]
  exact (Finset.card_le_card hsubset).trans Finset.card_le_two

end Fleet661

namespace Fleet661

section PrimePaletteProductBound

variable {p : ℕ} [Fact p.Prime]

/-- A proper nonempty palette controls the product of the two cardinalities. -/
theorem prime_palette_card_mul_bound_nonempty
    (A B : Finset (ZMod p × ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hD : (crossProducts A B).card < p) :
    A.card * B.card ≤ (p * (crossProducts A B).card) ^ 2 := by
  classical
  have hk : 1 ≤ (crossProducts A B).card := by
    apply Finset.one_le_card.mpr
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨_, mem_crossProducts ha hb⟩
  have hsum : A.card + B.card ≤ 2 * (p * (crossProducts A B).card) := by
    calc
      A.card + B.card ≤ p * ((crossProducts A B).card + 1) :=
        prime_palette_card_bound_nonempty A B hA hB hD
      _ ≤ p * ((crossProducts A B).card + (crossProducts A B).card) :=
        Nat.mul_le_mul_left p (Nat.add_le_add_left hk _)
      _ = 2 * (p * (crossProducts A B).card) := by ring
  have hsq := Nat.mul_le_mul hsum hsum
  have hsqZ :
      ((A.card : ℤ) + (B.card : ℤ)) * ((A.card : ℤ) + (B.card : ℤ)) ≤
        (2 * ((p : ℤ) * ((crossProducts A B).card : ℤ))) *
          (2 * ((p : ℤ) * ((crossProducts A B).card : ℤ))) := by
    exact_mod_cast hsq
  have hprodZ :
      (A.card : ℤ) * (B.card : ℤ) ≤
        ((p : ℤ) * ((crossProducts A B).card : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
  exact_mod_cast hprodZ

/--
Every prime-field product-distance palette controls the product cardinality.
Empty sets and the full-palette case are included.
-/
theorem prime_palette_card_mul_bound
    (A B : Finset (ZMod p × ZMod p)) :
    A.card * B.card ≤ (p * (crossProducts A B).card) ^ 2 := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain hB | hB := B.eq_empty_or_nonempty
  · simp [hB]
  by_cases hD : (crossProducts A B).card < p
  · exact prime_palette_card_mul_bound_nonempty A B hA hB hD
  · have hk : p ≤ (crossProducts A B).card := Nat.le_of_not_lt hD
    have hAcap : A.card ≤ p * p := by
      simpa using Finset.card_le_card (Finset.subset_univ A)
    have hBcap : B.card ≤ p * p := by
      simpa using Finset.card_le_card (Finset.subset_univ B)
    have hcap : p * p ≤ p * (crossProducts A B).card :=
      Nat.mul_le_mul_left p hk
    simpa only [pow_two] using
      Nat.mul_le_mul (hAcap.trans hcap) (hBcap.trans hcap)

end PrimePaletteProductBound

end Fleet661


namespace Fleet661

theorem prime_squaredDistancePalette_card_mul_bound
    {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (r : ZMod p) (hr : r ^ 2 = -1)
    (A B : Finset (ZMod p × ZMod p)) :
    A.card * B.card ≤ (p * (squaredDistancePalette A B).card) ^ 2 := by
  classical
  have hinj := splitCoordinates_injective hp2 r hr
  have hcardA : (A.image (splitCoordinates r)).card = A.card :=
    Finset.card_image_of_injective A hinj
  have hcardB : (B.image (splitCoordinates r)).card = B.card :=
    Finset.card_image_of_injective B hinj
  have hpalette := crossProducts_image_splitCoordinates r hr A B
  have hbound := prime_palette_card_mul_bound
    (A.image (splitCoordinates r)) (B.image (splitCoordinates r))
  simpa only [hcardA, hcardB, hpalette] using hbound

end Fleet661

namespace Fleet661

/-- Cancel a nonzero natural square factor from a square.
This local helper avoids APIs added after the pinned Mathlib revision. -/
lemma nat_isSquare_of_mul_sq {x c : ℕ} (hc : c ≠ 0)
    (hs : IsSquare (x * c ^ 2)) : IsSquare x := by
  obtain ⟨d, hd⟩ := hs
  have hcd : c ∣ d := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (show (2 : ℕ) ≠ 0 by decide)).mp
    refine ⟨x, ?_⟩
    calc
      d ^ 2 = x * c ^ 2 := by simpa only [pow_two] using hd.symm
      _ = c ^ 2 * x := by ring
  obtain ⟨e, rfl⟩ := hcd
  refine ⟨e, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hc)
  calc
    x * c ^ 2 = (c * e) * (c * e) := hd
    _ = (e * e) * c ^ 2 := by ring

/-- Square-product partners of a squarefree natural number are exactly
its multiples by squares; this direction suffices for counting. -/
lemma nat_squarefree_square_partner {d k : ℕ}
    (hd : Squarefree d) (hs : IsSquare (d * k)) :
    ∃ a : ℕ, k = a ^ 2 * d := by
  obtain ⟨c, hc⟩ := hs
  have hdc : d ∣ c := by
    apply (hd.dvd_pow_iff_dvd (show (2 : ℕ) ≠ 0 by decide)).mp
    exact ⟨k, by simpa only [pow_two] using hc.symm⟩
  obtain ⟨a, rfl⟩ := hdc
  refine ⟨a, ?_⟩
  apply mul_left_cancel₀ hd.ne_zero
  calc
    d * k = (d * a) * (d * a) := hc
    _ = d * (a ^ 2 * d) := by ring

/-- For fixed positive j, every positive square-product partner k ≤ h
has the same squarefree part and is parametrized by 1 ≤ a ≤ sqrt h. -/
lemma nat_square_product_partner_parameters (j h : ℕ) (hj : 0 < j) :
    ∃ d : ℕ, Squarefree d ∧
      ∀ k ∈ Finset.Icc 1 h, IsSquare (j * k) →
        ∃ a ∈ Finset.Icc 1 (Nat.sqrt h), k = a ^ 2 * d := by
  obtain ⟨d, b, hd, hb, hrep, hsf⟩ := Nat.sq_mul_squarefree_of_pos hj
  refine ⟨d, hsf, ?_⟩
  intro k hk hsq
  have hscaled : IsSquare ((d * k) * b ^ 2) := by
    have heq : (d * k) * b ^ 2 = j * k := by
      rw [← hrep]
      ring
    simpa only [heq] using hsq
  obtain ⟨a, hka⟩ := nat_squarefree_square_partner hsf
    (nat_isSquare_of_mul_sq (Nat.ne_of_gt hb) hscaled)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkh : k ≤ h := (Finset.mem_Icc.mp hk).2
  have ha : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0] at hka
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hka
    omega
  have hasq : a ^ 2 ≤ h := by
    calc
      a ^ 2 ≤ a ^ 2 * d := by
        simpa only [mul_one] using
          (Nat.mul_le_mul_left (a ^ 2) (show 1 ≤ d by omega))
      _ = k := hka.symm
      _ ≤ h := hkh
  refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt'.mpr hasq⟩, hka⟩

lemma card_square_product_partners_le_sqrt (j h : ℕ) (hj : 0 < j) :
    ((Finset.Icc 1 h).filter (fun k => IsSquare (j * k))).card ≤ Nat.sqrt h := by
  classical
  obtain ⟨d, hd, hparam⟩ := nat_square_product_partner_parameters j h hj
  have hsub :
      (Finset.Icc 1 h).filter (fun k => IsSquare (j * k)) ⊆
        (Finset.Icc 1 (Nat.sqrt h)).image (fun a => a ^ 2 * d) := by
    intro k hk
    obtain ⟨a, ha, hka⟩ := hparam k (Finset.mem_filter.mp hk).1
      (Finset.mem_filter.mp hk).2
    exact Finset.mem_image.mpr ⟨a, ha, hka.symm⟩
  calc
    _ ≤ ((Finset.Icc 1 (Nat.sqrt h)).image (fun a => a ^ 2 * d)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (Nat.sqrt h)).card := Finset.card_image_le
    _ = Nat.sqrt h := by simp

def squareProductPairs (h : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 h) ×ˢ (Finset.Icc 1 h)).filter
    (fun jk => IsSquare (jk.1 * jk.2))

def nonsquareProductPairs (h : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 h) ×ˢ (Finset.Icc 1 h)).filter
    (fun jk => ¬ IsSquare (jk.1 * jk.2))

lemma card_squareProductPairs_le (h : ℕ) :
    (squareProductPairs h).card ≤ h * Nat.sqrt h := by
  classical
  have hmaps : ∀ jk ∈ squareProductPairs h, jk.1 ∈ Finset.Icc 1 h := by
    intro jk hjk
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hjk).1).1
  calc
    (squareProductPairs h).card ≤ Nat.sqrt h * (Finset.Icc 1 h).card := by
      apply Finset.card_le_mul_card_image_of_maps_to
        (f := Prod.fst) hmaps (Nat.sqrt h)
      intro j hj
      have hfiber :
          ((squareProductPairs h).filter (fun jk => jk.1 = j)).card ≤
            ((Finset.Icc 1 h).filter (fun k => IsSquare (j * k))).card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro jk hjk
          obtain ⟨hjk, hfst⟩ := Finset.mem_filter.mp hjk
          obtain ⟨hprod, hsq⟩ := Finset.mem_filter.mp hjk
          refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, ?_⟩
          simpa only [hfst] using hsq
        · intro x hx y hy hxy
          apply Prod.ext
          · exact (Finset.mem_filter.mp hx).2.trans
              (Finset.mem_filter.mp hy).2.symm
          · exact hxy
      exact hfiber.trans (card_square_product_partners_le_sqrt j h
        (by have := (Finset.mem_Icc.mp hj).1; omega))
    _ = h * Nat.sqrt h := by simp [mul_comm]

/-- Exact square-root lower bound; unlike the later corollary, this is valid
for every natural h, including zero. -/
theorem nat_card_nonsquare_product_pairs_lower (h : ℕ) :
    h * (h - Nat.sqrt h) ≤ (nonsquareProductPairs h).card := by
  classical
  have hbad := card_squareProductPairs_le h
  have hpartition :
      (squareProductPairs h).card + (nonsquareProductPairs h).card = h * h := by
    simpa [squareProductPairs, nonsquareProductPairs] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.Icc 1 h) ×ˢ (Finset.Icc 1 h))
        (fun jk : ℕ × ℕ => IsSquare (jk.1 * jk.2)))
  have hsplit :
      h * (h - Nat.sqrt h) + h * Nat.sqrt h = h * h := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.sqrt_le_self h)]
  omega

/-- Integer form of the lower bound "at least half of all ordered pairs". -/
theorem nat_sq_le_twice_card_nonsquare_product_pairs (h : ℕ) (hh : 4 ≤ h) :
    h ^ 2 ≤ 2 * (nonsquareProductPairs h).card := by
  have hs2 : 2 ≤ Nat.sqrt h := by
    apply Nat.le_sqrt'.mpr
    change 4 ≤ h
    exact hh
  have hs : 2 * Nat.sqrt h ≤ h := by
    calc
      2 * Nat.sqrt h ≤ Nat.sqrt h * Nat.sqrt h :=
        Nat.mul_le_mul_right (Nat.sqrt h) hs2
      _ ≤ h := Nat.sqrt_le h
  have hscaled : h * (2 * Nat.sqrt h) ≤ h * h :=
    Nat.mul_le_mul_left h hs
  have hsplit :
      h * (h - Nat.sqrt h) + h * Nat.sqrt h = h * h := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.sqrt_le_self h)]
  have hgood := nat_card_nonsquare_product_pairs_lower h
  nlinarith

end Fleet661

namespace Fleet661

noncomputable def columnSquaredDistances (h : ℕ) (u v : ℝ) : Finset ℝ := by
  classical
  exact ((Finset.Icc 1 h) ×ˢ (Finset.Icc 1 h)).image
    (fun jk => u ^ 2 +
      (Real.sqrt (jk.1 : ℝ) - Real.sqrt (jk.2 : ℝ) - v) ^ 2)

lemma card_nonsquareProductPairs_le_two_mul_columnSquaredDistances
    (h : ℕ) (u v : ℝ) :
    (nonsquareProductPairs h).card ≤ 2 * (columnSquaredDistances h u v).card := by
  classical
  let delta : ℕ × ℕ → ℝ :=
    fun jk => Real.sqrt (jk.1 : ℝ) - Real.sqrt (jk.2 : ℝ)
  let R : Finset ℝ := (nonsquareProductPairs h).image delta
  have hinj : Set.InjOn delta (nonsquareProductPairs h) := by
    intro a ha b hb heq
    have hns : ¬ IsSquare (a.1 * a.2) := (Finset.mem_filter.mp ha).2
    have hab := nat_sqrt_sub_injective_of_not_isSquare_mul hns heq
    exact Prod.ext hab.1 hab.2
  have hR : R.card = (nonsquareProductPairs h).card :=
    Finset.card_image_of_injOn hinj
  have hsub :
      R.image (fun x => u ^ 2 + (x - v) ^ 2) ⊆ columnSquaredDistances h u v := by
    intro z hz
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hz
    obtain ⟨jk, hjk, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr
      ⟨jk, (Finset.mem_filter.mp hjk).1, heq⟩
  calc
    (nonsquareProductPairs h).card = R.card := hR.symm
    _ ≤ 2 * (R.image (fun x => u ^ 2 + (x - v) ^ 2)).card :=
      card_le_two_mul_card_image_shifted_square R u v
    _ ≤ 2 * (columnSquaredDistances h u v).card :=
      Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)

/-- Exact square-root form, valid for every natural column height. -/
theorem columnSquaredDistances_card_lower (h : ℕ) (u v : ℝ) :
    h * (h - Nat.sqrt h) ≤ 2 * (columnSquaredDistances h u v).card :=
  (nat_card_nonsquare_product_pairs_lower h).trans
    (card_nonsquareProductPairs_le_two_mul_columnSquaredDistances h u v)

/-- Every real translation of a radical column determines at least a quarter
of the square of its height in distinct squared distances. -/
theorem nat_sq_le_four_mul_columnSquaredDistances_card
    (h : ℕ) (hh : 4 ≤ h) (u v : ℝ) :
    h ^ 2 ≤ 4 * (columnSquaredDistances h u v).card := by
  have hcount := nat_sq_le_twice_card_nonsquare_product_pairs h hh
  have himage := card_nonsquareProductPairs_le_two_mul_columnSquaredDistances h u v
  omega

end Fleet661

namespace Fleet661

noncomputable def radicalColumn (h : ℕ) (x : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.Icc 1 h).image (fun (j : ℕ) =>
    (WithLp.toLp 2 ![x, Real.sqrt (j : ℝ)] :
      EuclideanSpace ℝ (Fin 2)))

noncomputable def shiftedRadicalColumn (h : ℕ) (x u v : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.Icc 1 h).image (fun (k : ℕ) =>
    (WithLp.toLp 2 ![x + u, Real.sqrt (k : ℝ) + v] :
      EuclideanSpace ℝ (Fin 2)))

lemma radicalColumn_point_dist_sq (x u v : ℝ) (j k : ℕ) :
    dist (WithLp.toLp 2 ![x, Real.sqrt (j : ℝ)] :
        EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![x + u, Real.sqrt (k : ℝ) + v]) ^ 2 =
      u ^ 2 + (Real.sqrt (j : ℝ) - Real.sqrt (k : ℝ) - v) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist x (x + u) ^ 2 +
      dist (Real.sqrt (j : ℝ)) (Real.sqrt (k : ℝ) + v) ^ 2 =
    u ^ 2 + (Real.sqrt (j : ℝ) - Real.sqrt (k : ℝ) - v) ^ 2
  simp only [Real.dist_eq, sq_abs]
  ring

lemma columnSquaredDistances_subset_sq_image_crossDistanceSet
    (h : ℕ) (x u v : ℝ) :
    columnSquaredDistances h u v ⊆
      (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).image (fun d : ℝ => d ^ 2) := by
  classical
  intro z hz
  obtain ⟨⟨j, k⟩, hjk, hvalue⟩ := Finset.mem_image.mp hz
  obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
  let P : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![x, Real.sqrt (j : ℝ)]
  let Q : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![x + u, Real.sqrt (k : ℝ) + v]
  have hP : P ∈ radicalColumn h x :=
    Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hQ : Q ∈ shiftedRadicalColumn h x u v :=
    Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hdist : dist P Q ∈
      Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v) :=
    Finset.mem_image.mpr
      ⟨(P, Q), Finset.mem_product.mpr ⟨hP, hQ⟩, rfl⟩
  exact Finset.mem_image.mpr
    ⟨dist P Q, hdist, (radicalColumn_point_dist_sq x u v j k).trans hvalue⟩

lemma columnSquaredDistances_card_le_crossDistanceSet
    (h : ℕ) (x u v : ℝ) :
    (columnSquaredDistances h u v).card ≤
      (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).card := by
  classical
  exact (Finset.card_le_card
    (columnSquaredDistances_subset_sq_image_crossDistanceSet h x u v)).trans
    Finset.card_image_le

/-- Exact square-root lower bound for actual Euclidean cross distances
between a radical column and any of its real translates. -/
theorem radicalColumn_crossDistanceSet_card_lower
    (h : ℕ) (x u v : ℝ) :
    h * (h - Nat.sqrt h) ≤
      2 * (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).card :=
  (columnSquaredDistances_card_lower h u v).trans
    (Nat.mul_le_mul_left 2
      (columnSquaredDistances_card_le_crossDistanceSet h x u v))

/-- Every translated radical column of height at least four
determines at least one quarter of the height squared in cross distances. -/
theorem nat_sq_le_four_mul_radicalColumn_crossDistanceSet_card
    (h : ℕ) (hh : 4 ≤ h) (x u v : ℝ) :
    h ^ 2 ≤
      4 * (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).card :=
  (nat_sq_le_four_mul_columnSquaredDistances_card h hh u v).trans
    (Nat.mul_le_mul_left 4
      (columnSquaredDistances_card_le_crossDistanceSet h x u v))

end Fleet661

namespace Fleet661

noncomputable def elekesBlock (m s : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.Icc 1 s).biUnion (fun (i : ℕ) =>
    (Finset.Icc (s ^ 2 + 1 - i ^ 2) (s ^ 2 + m * s - i ^ 2)).image
      (fun (j : ℕ) => (WithLp.toLp 2 ![(i : ℝ), Real.sqrt (j : ℝ)] :
        EuclideanSpace ℝ (Fin 2))))

noncomputable def shiftedElekesBlock (m s : ℕ) (u v : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.Icc 1 s).biUnion (fun (i : ℕ) =>
    (Finset.Icc (s ^ 2 + 1 - i ^ 2) (s ^ 2 + m * s - i ^ 2)).image
      (fun (j : ℕ) => (WithLp.toLp 2 ![(i : ℝ) + u, Real.sqrt (j : ℝ) + v] :
        EuclideanSpace ℝ (Fin 2))))

lemma radicalColumn_subset_elekesBlock (m s : ℕ) (hs : 1 ≤ s) :
    radicalColumn (m * s) (s : ℝ) ⊆ elekesBlock m s := by
  classical
  intro P hP
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
  refine Finset.mem_biUnion.mpr
    ⟨s, Finset.mem_Icc.mpr ⟨hs, le_rfl⟩, ?_⟩
  refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
  simpa only [Nat.add_sub_cancel_left] using hj

lemma shiftedRadicalColumn_subset_shiftedElekesBlock
    (m s : ℕ) (hs : 1 ≤ s) (u v : ℝ) :
    shiftedRadicalColumn (m * s) (s : ℝ) u v ⊆
      shiftedElekesBlock m s u v := by
  classical
  intro P hP
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
  refine Finset.mem_biUnion.mpr
    ⟨s, Finset.mem_Icc.mpr ⟨hs, le_rfl⟩, ?_⟩
  refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
  simpa only [Nat.add_sub_cancel_left] using hj

lemma crossDistanceSet_mono
    {X : Type*} [MetricSpace X]
    {A B A' B' : Finset X} (hA : A ⊆ A') (hB : B ⊆ B') :
    Erdos661.crossDistanceSet A B ⊆ Erdos661.crossDistanceSet A' B' := by
  classical
  intro d hd
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨hA ha, hB hb⟩, rfl⟩

/-- The last columns already force the square-root lower bound
for the complete blocks and any real translation. -/
theorem elekesBlock_crossDistanceSet_card_lower
    (m s : ℕ) (hs : 1 ≤ s) (u v : ℝ) :
    (m * s) * (m * s - Nat.sqrt (m * s)) ≤
      2 * (Erdos661.crossDistanceSet (elekesBlock m s)
        (shiftedElekesBlock m s u v)).card := by
  have hcolumn :=
    radicalColumn_crossDistanceSet_card_lower (m * s) (s : ℝ) u v
  have hsubset := crossDistanceSet_mono
    (radicalColumn_subset_elekesBlock m s hs)
    (shiftedRadicalColumn_subset_shiftedElekesBlock m s hs u v)
  exact hcolumn.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsubset))

/-- A literal Elekes block and any real translate determine at least
one quarter of the square of the final-column height in cross distances. -/
theorem nat_sq_le_four_mul_elekesBlock_crossDistanceSet_card
    (m s : ℕ) (hs : 1 ≤ s) (hms : 4 ≤ m * s) (u v : ℝ) :
    (m * s) ^ 2 ≤
      4 * (Erdos661.crossDistanceSet (elekesBlock m s)
        (shiftedElekesBlock m s u v)).card := by
  have hcolumn :=
    nat_sq_le_four_mul_radicalColumn_crossDistanceSet_card
      (m * s) hms (s : ℝ) u v
  have hsubset := crossDistanceSet_mono
    (radicalColumn_subset_elekesBlock m s hs)
    (shiftedRadicalColumn_subset_shiftedElekesBlock m s hs u v)
  exact hcolumn.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card hsubset))

lemma euclidean_pair_add (a b u v : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 ![u, v] =
      WithLp.toLp 2 ![a + u, b + v] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The coordinate definition is exactly translation by the vector (u,v). -/
theorem shiftedElekesBlock_eq_image_add
    (m s : ℕ) (u v : ℝ) :
    shiftedElekesBlock m s u v =
      (elekesBlock m s).image (fun P =>
        P + (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzi
    refine Finset.mem_image.mpr
      ⟨(WithLp.toLp 2 ![(i : ℝ), Real.sqrt (j : ℝ)] :
        EuclideanSpace ℝ (Fin 2)), ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
    · exact euclidean_pair_add (i : ℝ) (Real.sqrt (j : ℝ)) u v
  · intro hz
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi, hPi⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hPi
    refine Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, ?_⟩⟩
    exact (euclidean_pair_add (i : ℝ) (Real.sqrt (j : ℝ)) u v).symm

end Fleet661

namespace Fleet661

lemma elekesColumn_point_injective (x : ℝ) :
    Function.Injective (fun (j : ℕ) =>
      (WithLp.toLp 2 ![x, Real.sqrt (j : ℝ)] :
        EuclideanSpace ℝ (Fin 2))) := by
  intro j k hjk
  have hroot : Real.sqrt (j : ℝ) = Real.sqrt (k : ℝ) :=
    congrArg (fun P : EuclideanSpace ℝ (Fin 2) => P (1 : Fin 2)) hjk
  have hsq := congrArg (fun r : ℝ => r ^ 2) hroot
  rw [Real.sq_sqrt (Nat.cast_nonneg j),
    Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
  exact_mod_cast hsq

/-- The exact size of the literal block, including the zero-parameter cases. -/
theorem elekesBlock_card (m s : ℕ) :
    (elekesBlock m s).card = m * s ^ 2 := by
  classical
  let C : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) := fun (i : ℕ) =>
    (Finset.Icc (s ^ 2 + 1 - i ^ 2) (s ^ 2 + m * s - i ^ 2)).image
      (fun (j : ℕ) =>
        (WithLp.toLp 2 ![(i : ℝ), Real.sqrt (j : ℝ)] :
          EuclideanSpace ℝ (Fin 2)))
  have hC (i : ℕ) (hi : i ∈ Finset.Icc 1 s) : (C i).card = m * s := by
    calc
      (C i).card =
          (Finset.Icc (s ^ 2 + 1 - i ^ 2) (s ^ 2 + m * s - i ^ 2)).card :=
        Finset.card_image_of_injective _ (elekesColumn_point_injective (i : ℝ))
      _ = m * s := by
        rw [Nat.card_Icc]
        have hisq : i ^ 2 ≤ s ^ 2 := by
          simpa only [pow_two] using
            (Nat.mul_self_le_mul_self (Finset.mem_Icc.mp hi).2)
        omega
  have hdisjoint :
      (Finset.Icc 1 s : Set ℕ).PairwiseDisjoint C := by
    intro i hi k hk hik
    apply Finset.disjoint_left.mpr
    intro P hPi hPk
    obtain ⟨j, _, hjP⟩ := Finset.mem_image.mp hPi
    obtain ⟨l, _, hlP⟩ := Finset.mem_image.mp hPk
    have hcoord : (i : ℝ) = (k : ℝ) :=
      congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q (0 : Fin 2))
        (hjP.trans hlP.symm)
    apply hik
    exact_mod_cast hcoord
  calc
    (elekesBlock m s).card = ((Finset.Icc 1 s).biUnion C).card := rfl
    _ = ∑ i ∈ Finset.Icc 1 s, (C i).card := Finset.card_biUnion hdisjoint
    _ = ∑ _i ∈ Finset.Icc 1 s, m * s := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hC i hi
    _ = s * (m * s) := by simp
    _ = m * s ^ 2 := by ring

/-- Translation preserves the exact block size. -/
theorem shiftedElekesBlock_card (m s : ℕ) (u v : ℝ) :
    (shiftedElekesBlock m s u v).card = m * s ^ 2 := by
  classical
  have hinj : Function.Injective (fun P : EuclideanSpace ℝ (Fin 2) =>
      P + (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))) := by
    intro P Q hPQ
    exact add_right_cancel hPQ
  rw [shiftedElekesBlock_eq_image_add,
    Finset.card_image_of_injective _ hinj, elekesBlock_card]

/-- In terms of the actual number n of points in each block,
the translated-block obstruction is m*n ≤ 4 times the distance count. -/
theorem elekesBlock_mul_card_le_four_mul_crossDistanceSet_card
    (m s : ℕ) (hs : 1 ≤ s) (hms : 4 ≤ m * s) (u v : ℝ) :
    m * (elekesBlock m s).card ≤
      4 * (Erdos661.crossDistanceSet (elekesBlock m s)
        (shiftedElekesBlock m s u v)).card := by
  calc
    m * (elekesBlock m s).card = (m * s) ^ 2 := by
      rw [elekesBlock_card]
      ring
    _ ≤ 4 * (Erdos661.crossDistanceSet (elekesBlock m s)
        (shiftedElekesBlock m s u v)).card :=
      nat_sq_le_four_mul_elekesBlock_crossDistanceSet_card m s hs hms u v

end Fleet661

open scoped Pointwise

namespace Fleet661

noncomputable def crossedRationalLeftPoint (scale : ℝ) (x y : ℚ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x : ℝ), scale * (y : ℝ)]

noncomputable def crossedRationalRightPoint (scale : ℝ) (x y : ℚ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![scale * (x : ℝ), (y : ℝ)]

noncomputable def crossedRationalLeft (X Y : Finset ℚ) (scale : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (X ×ˢ Y).image (fun xy : ℚ × ℚ =>
    crossedRationalLeftPoint scale xy.1 xy.2)

noncomputable def crossedRationalRight (X Y : Finset ℚ) (scale : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (X ×ˢ Y).image (fun xy : ℚ × ℚ =>
    crossedRationalRightPoint scale xy.1 xy.2)

lemma crossedRational_point_dist_sq (scale : ℝ) (x y z w : ℚ) :
    dist (crossedRationalLeftPoint scale x y)
      (crossedRationalRightPoint scale z w) ^ 2 =
      ((x : ℝ) - scale * (z : ℝ)) ^ 2 +
        (scale * (y : ℝ) - (w : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist (x : ℝ) (scale * (z : ℝ)) ^ 2 +
      dist (scale * (y : ℝ)) (w : ℝ) ^ 2 =
    ((x : ℝ) - scale * (z : ℝ)) ^ 2 +
      (scale * (y : ℝ) - (w : ℝ)) ^ 2
  simp only [Real.dist_eq, sq_abs]

lemma irrational_mul_rat_eq_rat_forces_zero
    {scale : ℝ} (hscale : Irrational scale) {q r : ℚ}
    (h : scale * (q : ℝ) = (r : ℝ)) : q = 0 := by
  by_contra hq
  exact (hscale.mul_ratCast hq).ne_rat r h

/-- Positive rational first coordinates remove both possible square collisions. -/
lemma irrational_scaled_rat_sub_sq_injective
    {scale : ℝ} (hscale : Irrational scale) {y w y' w' : ℚ}
    (hy : 0 < y) (hy' : 0 < y')
    (heq : (scale * (y : ℝ) - (w : ℝ)) ^ 2 =
      (scale * (y' : ℝ) - (w' : ℝ)) ^ 2) :
    y = y' ∧ w = w' := by
  have hfactor :
      ((scale * (y : ℝ) - (w : ℝ)) -
          (scale * (y' : ℝ) - (w' : ℝ))) *
        ((scale * (y : ℝ) - (w : ℝ)) +
          (scale * (y' : ℝ) - (w' : ℝ))) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hfactor with hdiff | hsum
  · have hlinear :
        scale * ((y - y' : ℚ) : ℝ) = ((w - w' : ℚ) : ℝ) := by
      push_cast
      linear_combination hdiff
    have hzero : y - y' = 0 :=
      irrational_mul_rat_eq_rat_forces_zero hscale hlinear
    have hyy : y = y' := sub_eq_zero.mp hzero
    have hww : (w : ℝ) = (w' : ℝ) := by
      rw [hyy] at hdiff
      linarith only [hdiff]
    exact ⟨hyy, by exact_mod_cast hww⟩
  · have hlinear :
        scale * ((y + y' : ℚ) : ℝ) = ((w + w' : ℚ) : ℝ) := by
      push_cast
      linear_combination hsum
    have hzero : y + y' = 0 :=
      irrational_mul_rat_eq_rat_forces_zero hscale hlinear
    exact False.elim ((ne_of_gt (add_pos hy hy')) hzero)

lemma crossedRational_fixed_horizontal_injective
    (scale : ℝ) (hscale : Irrational scale) (x z : ℚ)
    (Y : Finset ℚ) (hYpos : ∀ y ∈ Y, 0 < y) :
    Set.InjOn
      (fun yw : ℚ × ℚ =>
        dist (crossedRationalLeftPoint scale x yw.1)
          (crossedRationalRightPoint scale z yw.2))
      ((Finset.product Y Y : Finset (ℚ × ℚ)) : Set (ℚ × ℚ)) := by
  intro p hp q hq heq
  have hsq := congrArg (fun r : ℝ => r ^ 2) heq
  simp only [crossedRational_point_dist_sq] at hsq
  have hpq := irrational_scaled_rat_sub_sq_injective hscale
    (hYpos p.1 (Finset.mem_product.mp hp).1)
    (hYpos q.1 (Finset.mem_product.mp hq).1)
    (add_left_cancel hsq)
  exact Prod.ext hpq.1 hpq.2

lemma crossedRational_fixed_vertical_injective
    (scale : ℝ) (hscale : Irrational scale) (y w : ℚ)
    (X : Finset ℚ) (hXpos : ∀ x ∈ X, 0 < x) :
    Set.InjOn
      (fun xz : ℚ × ℚ =>
        dist (crossedRationalLeftPoint scale xz.1 y)
          (crossedRationalRightPoint scale xz.2 w))
      ((Finset.product X X : Finset (ℚ × ℚ)) : Set (ℚ × ℚ)) := by
  intro p hp q hq heq
  have hsq := congrArg (fun r : ℝ => r ^ 2) heq
  simp only [crossedRational_point_dist_sq] at hsq
  have hhorizontal := add_right_cancel hsq
  have hswap :
      (scale * (p.2 : ℝ) - (p.1 : ℝ)) ^ 2 =
        (scale * (q.2 : ℝ) - (q.1 : ℝ)) ^ 2 := by
    linear_combination hhorizontal
  have hpq := irrational_scaled_rat_sub_sq_injective hscale
    (hXpos p.2 (Finset.mem_product.mp hp).2)
    (hXpos q.2 (Finset.mem_product.mp hq).2)
    hswap
  exact Prod.ext hpq.2 hpq.1

lemma crossedRational_Y_card_sq_le
    (X Y : Finset ℚ) (scale : ℝ) (hscale : Irrational scale)
    (hX : X.Nonempty) (hYpos : ∀ y ∈ Y, 0 < y) :
    Y.card ^ 2 ≤
      (Erdos661.crossDistanceSet (crossedRationalLeft X Y scale)
        (crossedRationalRight X Y scale)).card := by
  classical
  obtain ⟨x, hx⟩ := hX
  let f : ℚ × ℚ → ℝ := fun yw =>
    dist (crossedRationalLeftPoint scale x yw.1)
      (crossedRationalRightPoint scale x yw.2)
  have hbound : (Y ×ˢ Y).card ≤
      (Erdos661.crossDistanceSet (crossedRationalLeft X Y scale)
        (crossedRationalRight X Y scale)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hL : crossedRationalLeftPoint scale x p.1 ∈
          crossedRationalLeft X Y scale :=
        Finset.mem_image.mpr
          ⟨(x, p.1), Finset.mem_product.mpr ⟨hx, hp1⟩, rfl⟩
      have hR : crossedRationalRightPoint scale x p.2 ∈
          crossedRationalRight X Y scale :=
        Finset.mem_image.mpr
          ⟨(x, p.2), Finset.mem_product.mpr ⟨hx, hp2⟩, rfl⟩
      exact Finset.mem_image.mpr
        ⟨(crossedRationalLeftPoint scale x p.1,
          crossedRationalRightPoint scale x p.2),
          Finset.mem_product.mpr ⟨hL, hR⟩, rfl⟩
    · exact crossedRational_fixed_horizontal_injective scale hscale x x Y hYpos
  simpa only [Finset.card_product, pow_two] using hbound

lemma crossedRational_X_card_sq_le
    (X Y : Finset ℚ) (scale : ℝ) (hscale : Irrational scale)
    (hY : Y.Nonempty) (hXpos : ∀ x ∈ X, 0 < x) :
    X.card ^ 2 ≤
      (Erdos661.crossDistanceSet (crossedRationalLeft X Y scale)
        (crossedRationalRight X Y scale)).card := by
  classical
  obtain ⟨y, hy⟩ := hY
  let f : ℚ × ℚ → ℝ := fun xz =>
    dist (crossedRationalLeftPoint scale xz.1 y)
      (crossedRationalRightPoint scale xz.2 y)
  have hbound : (X ×ˢ X).card ≤
      (Erdos661.crossDistanceSet (crossedRationalLeft X Y scale)
        (crossedRationalRight X Y scale)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hL : crossedRationalLeftPoint scale p.1 y ∈
          crossedRationalLeft X Y scale :=
        Finset.mem_image.mpr
          ⟨(p.1, y), Finset.mem_product.mpr ⟨hp1, hy⟩, rfl⟩
      have hR : crossedRationalRightPoint scale p.2 y ∈
          crossedRationalRight X Y scale :=
        Finset.mem_image.mpr
          ⟨(p.2, y), Finset.mem_product.mpr ⟨hp2, hy⟩, rfl⟩
      exact Finset.mem_image.mpr
        ⟨(crossedRationalLeftPoint scale p.1 y,
          crossedRationalRightPoint scale p.2 y),
          Finset.mem_product.mpr ⟨hL, hR⟩, rfl⟩
    · exact crossedRational_fixed_vertical_injective scale hscale y y X hXpos
  simpa only [Finset.card_product, pow_two] using hbound

theorem crossedRational_max_card_sq_le
    (X Y : Finset ℚ) (scale : ℝ) (hscale : Irrational scale)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXpos : ∀ x ∈ X, 0 < x) (hYpos : ∀ y ∈ Y, 0 < y) :
    max (X.card ^ 2) (Y.card ^ 2) ≤
      (Erdos661.crossDistanceSet (crossedRationalLeft X Y scale)
        (crossedRationalRight X Y scale)).card :=
  max_le (crossedRational_X_card_sq_le X Y scale hscale hY hXpos)
    (crossedRational_Y_card_sq_le X Y scale hscale hX hYpos)

theorem crossedRational_product_card_le
    (X Y : Finset ℚ) (scale : ℝ) (hscale : Irrational scale)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXpos : ∀ x ∈ X, 0 < x) (hYpos : ∀ y ∈ Y, 0 < y) :
    X.card * Y.card ≤
      (Erdos661.crossDistanceSet (crossedRationalLeft X Y scale)
        (crossedRationalRight X Y scale)).card := by
  have hmax := crossedRational_max_card_sq_le X Y scale hscale hX hY hXpos hYpos
  have hprod : X.card * Y.card ≤ max (X.card ^ 2) (Y.card ^ 2) := by
    rcases le_total X.card Y.card with hXY | hYX
    · calc
        X.card * Y.card ≤ Y.card * Y.card := Nat.mul_le_mul_right Y.card hXY
        _ = Y.card ^ 2 := (pow_two Y.card).symm
        _ ≤ max (X.card ^ 2) (Y.card ^ 2) := le_max_right _ _
    · calc
        X.card * Y.card ≤ X.card * X.card := Nat.mul_le_mul_left X.card hYX
        _ = X.card ^ 2 := (pow_two X.card).symm
        _ ≤ max (X.card ^ 2) (Y.card ^ 2) := le_max_left _ _
  exact hprod.trans hmax

theorem crossedRationalLeft_card
    (X Y : Finset ℚ) (scale : ℝ) (hscale : Irrational scale) :
    (crossedRationalLeft X Y scale).card = X.card * Y.card := by
  classical
  have hinj : Function.Injective (fun xy : ℚ × ℚ =>
      crossedRationalLeftPoint scale xy.1 xy.2) := by
    intro p q hpq
    have hxR : (p.1 : ℝ) = (q.1 : ℝ) :=
      congrArg (fun P : EuclideanSpace ℝ (Fin 2) => P (0 : Fin 2)) hpq
    have hyR : scale * (p.2 : ℝ) = scale * (q.2 : ℝ) :=
      congrArg (fun P : EuclideanSpace ℝ (Fin 2) => P (1 : Fin 2)) hpq
    have hx : p.1 = q.1 := by exact_mod_cast hxR
    have hy : p.2 = q.2 := by
      have h : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ hscale.ne_zero hyR
      exact_mod_cast h
    exact Prod.ext hx hy
  calc
    (crossedRationalLeft X Y scale).card = (X ×ˢ Y).card :=
      Finset.card_image_of_injective _ hinj
    _ = X.card * Y.card := by simp only [Finset.card_product]

theorem crossedRationalRight_card
    (X Y : Finset ℚ) (scale : ℝ) (hscale : Irrational scale) :
    (crossedRationalRight X Y scale).card = X.card * Y.card := by
  classical
  have hinj : Function.Injective (fun xy : ℚ × ℚ =>
      crossedRationalRightPoint scale xy.1 xy.2) := by
    intro p q hpq
    have hxR : scale * (p.1 : ℝ) = scale * (q.1 : ℝ) :=
      congrArg (fun P : EuclideanSpace ℝ (Fin 2) => P (0 : Fin 2)) hpq
    have hyR : (p.2 : ℝ) = (q.2 : ℝ) :=
      congrArg (fun P : EuclideanSpace ℝ (Fin 2) => P (1 : Fin 2)) hpq
    have hx : p.1 = q.1 := by
      have h : (p.1 : ℝ) = (q.1 : ℝ) := mul_left_cancel₀ hscale.ne_zero hxR
      exact_mod_cast h
    have hy : p.2 = q.2 := by exact_mod_cast hyR
    exact Prod.ext hx hy
  calc
    (crossedRationalRight X Y scale).card = (X ×ˢ Y).card :=
      Finset.card_image_of_injective _ hinj
    _ = X.card * Y.card := by simp only [Finset.card_product]

theorem crossedRational_disjoint
    (X Y : Finset ℚ) (scale : ℝ) (hscale : Irrational scale)
    (hXpos : ∀ x ∈ X, 0 < x) :
    Disjoint (crossedRationalLeft X Y scale) (crossedRationalRight X Y scale) := by
  classical
  apply Finset.disjoint_left.mpr
  intro P hPleft hPright
  obtain ⟨⟨x, y⟩, hxy, hleft⟩ := Finset.mem_image.mp hPleft
  obtain ⟨⟨z, w⟩, hzw, hright⟩ := Finset.mem_image.mp hPright
  have hz : z ≠ 0 := ne_of_gt (hXpos z (Finset.mem_product.mp hzw).1)
  have hcoord : (x : ℝ) = scale * (z : ℝ) :=
    congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q (0 : Fin 2))
      (hleft.trans hright.symm)
  exact (hscale.mul_ratCast hz).ne_rat x hcoord.symm

end Fleet661

namespace Fleet661

noncomputable def binaryQuadraticValue (a b c : ℝ) (z : ℚ × ℚ) : ℝ :=
  a * (z.1 : ℝ) ^ 2 +
    2 * b * (z.1 : ℝ) * (z.2 : ℝ) +
    c * (z.2 : ℝ) ^ 2

def RatProportionalTriple (a b c : ℝ) : Prop :=
  ∃ (t : ℝ) (A B C : ℚ),
    a = t * (A : ℝ) ∧ b = t * (B : ℝ) ∧ c = t * (C : ℝ)

def rationalPairDet (u v : ℚ × ℚ) : ℚ :=
  u.1 * v.2 - u.2 * v.1

def rationalVeroneseDet (u v w : ℚ × ℚ) : ℚ :=
  u.1 ^ 2 * ((2 * v.1 * v.2) * w.2 ^ 2 - v.2 ^ 2 * (2 * w.1 * w.2)) -
    (2 * u.1 * u.2) * (v.1 ^ 2 * w.2 ^ 2 - v.2 ^ 2 * w.1 ^ 2) +
    u.2 ^ 2 * (v.1 ^ 2 * (2 * w.1 * w.2) - (2 * v.1 * v.2) * w.1 ^ 2)

lemma rationalVeroneseDet_factor (u v w : ℚ × ℚ) :
    rationalVeroneseDet u v w =
      2 * rationalPairDet u v * rationalPairDet u w * rationalPairDet v w := by
  dsimp only [rationalVeroneseDet, rationalPairDet]
  ring

lemma rat_det_zero_exists_multiple (u v : ℚ × ℚ)
    (hu : u ≠ 0) (hdet : rationalPairDet u v = 0) :
    ∃ t : ℚ, v = (t * u.1, t * u.2) := by
  have hcross : u.1 * v.2 = u.2 * v.1 := sub_eq_zero.mp hdet
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := by
      intro h
      exact hu (Prod.ext hu1 h)
    have hmul : u.2 * v.1 = 0 := by
      rw [← hcross, hu1, zero_mul]
    have hv1 : v.1 = 0 := (mul_eq_zero.mp hmul).resolve_left hu2
    refine ⟨v.2 / u.2, ?_⟩
    apply Prod.ext
    · change v.1 = (v.2 / u.2) * u.1
      simp only [hv1, hu1, mul_zero]
    · change v.2 = (v.2 / u.2) * u.2
      field_simp [hu2]
  · refine ⟨v.1 / u.1, ?_⟩
    apply Prod.ext
    · change v.1 = (v.1 / u.1) * u.1
      field_simp [hu1]
    · change v.2 = (v.1 / u.1) * u.2
      calc
        v.2 = (u.1 * v.2) / u.1 := by
          field_simp [hu1]
        _ = (u.2 * v.1) / u.1 := by rw [hcross]
        _ = (v.1 / u.1) * u.2 := by ring

lemma binaryQuadraticValue_multiple (a b c : ℝ) (u : ℚ × ℚ) (t : ℚ) :
    binaryQuadraticValue a b c (t * u.1, t * u.2) =
      (t : ℝ) ^ 2 * binaryQuadraticValue a b c u := by
  dsimp only [binaryQuadraticValue]
  push_cast
  ring

lemma same_nonzero_level_det_zero
    (a b c r : ℝ) (hr : r ≠ 0) (u v : ℚ × ℚ)
    (hu : binaryQuadraticValue a b c u = r)
    (hv : binaryQuadraticValue a b c v = r)
    (hdet : rationalPairDet u v = 0) :
    v = u ∨ v = -u := by
  have hu0 : u ≠ 0 := by
    intro h
    apply hr
    simpa [binaryQuadraticValue, h] using hu.symm
  obtain ⟨t, hmultiple⟩ := rat_det_zero_exists_multiple u v hu0 hdet
  have hscaled : (t : ℝ) ^ 2 * r = r := by
    have h := hv
    rw [hmultiple, binaryQuadraticValue_multiple, hu] at h
    exact h
  have htR : (t : ℝ) ^ 2 = 1 := by
    apply mul_right_cancel₀ hr
    simpa only [one_mul] using hscaled
  have htQ : t ^ 2 = 1 := by exact_mod_cast htR
  have hfactor : (t - 1) * (t + 1) = 0 := by
    linear_combination htQ
  rcases mul_eq_zero.mp hfactor with hminus | hplus
  · have ht : t = 1 := sub_eq_zero.mp hminus
    left
    simpa only [ht, one_mul] using hmultiple
  · have ht : t = -1 := by linarith only [hplus]
    right
    have hpair : v = (-u.1, -u.2) := by
      simpa only [ht, neg_one_mul] using hmultiple
    apply Prod.ext
    · simpa only [Prod.fst_neg] using congrArg Prod.fst hpair
    · simpa only [Prod.snd_neg] using congrArg Prod.snd hpair

/-- Cramer identities for a rational coefficient matrix and constant right side. -/
lemma rational_three_equations_force_proportional
    {a b c r : ℝ} (A B C D E F G H I : ℚ)
    (hdet :
      A * (E * I - F * H) - B * (D * I - F * G) +
        C * (D * H - E * G) ≠ 0)
    (h1 : a * (A : ℝ) + b * (B : ℝ) + c * (C : ℝ) = r)
    (h2 : a * (D : ℝ) + b * (E : ℝ) + c * (F : ℝ) = r)
    (h3 : a * (G : ℝ) + b * (H : ℝ) + c * (I : ℝ) = r) :
    RatProportionalTriple a b c := by
  let detQ : ℚ :=
    A * (E * I - F * H) - B * (D * I - F * G) + C * (D * H - E * G)
  let numA : ℚ := (E * I - F * H) + (C * H - B * I) + (B * F - C * E)
  let numB : ℚ := (F * G - D * I) + (A * I - C * G) + (C * D - A * F)
  let numC : ℚ := (D * H - E * G) + (B * G - A * H) + (A * E - B * D)
  have hdetQ : detQ ≠ 0 := hdet
  have hdetR : (detQ : ℝ) ≠ 0 := by exact_mod_cast hdetQ
  have hA : a * (detQ : ℝ) = r * (numA : ℝ) := by
    dsimp only [detQ, numA]
    push_cast
    linear_combination
      ((E : ℝ) * (I : ℝ) - (F : ℝ) * (H : ℝ)) * h1 +
      ((C : ℝ) * (H : ℝ) - (B : ℝ) * (I : ℝ)) * h2 +
      ((B : ℝ) * (F : ℝ) - (C : ℝ) * (E : ℝ)) * h3
  have hB : b * (detQ : ℝ) = r * (numB : ℝ) := by
    dsimp only [detQ, numB]
    push_cast
    linear_combination
      ((F : ℝ) * (G : ℝ) - (D : ℝ) * (I : ℝ)) * h1 +
      ((A : ℝ) * (I : ℝ) - (C : ℝ) * (G : ℝ)) * h2 +
      ((C : ℝ) * (D : ℝ) - (A : ℝ) * (F : ℝ)) * h3
  have hC : c * (detQ : ℝ) = r * (numC : ℝ) := by
    dsimp only [detQ, numC]
    push_cast
    linear_combination
      ((D : ℝ) * (H : ℝ) - (E : ℝ) * (G : ℝ)) * h1 +
      ((B : ℝ) * (G : ℝ) - (A : ℝ) * (H : ℝ)) * h2 +
      ((A : ℝ) * (E : ℝ) - (B : ℝ) * (D : ℝ)) * h3
  refine ⟨r, numA / detQ, numB / detQ, numC / detQ, ?_, ?_, ?_⟩
  · push_cast
    rw [← mul_div_assoc]
    exact (eq_div_iff hdetR).2 hA
  · push_cast
    rw [← mul_div_assoc]
    exact (eq_div_iff hdetR).2 hB
  · push_cast
    rw [← mul_div_assoc]
    exact (eq_div_iff hdetR).2 hC

lemma three_nonparallel_level_points_proportional
    (a b c r : ℝ) (u v w : ℚ × ℚ)
    (hu : binaryQuadraticValue a b c u = r)
    (hv : binaryQuadraticValue a b c v = r)
    (hw : binaryQuadraticValue a b c w = r)
    (huv : rationalPairDet u v ≠ 0)
    (huw : rationalPairDet u w ≠ 0)
    (hvw : rationalPairDet v w ≠ 0) :
    RatProportionalTriple a b c := by
  apply rational_three_equations_force_proportional (r := r)
    (u.1 ^ 2) (2 * u.1 * u.2) (u.2 ^ 2)
    (v.1 ^ 2) (2 * v.1 * v.2) (v.2 ^ 2)
    (w.1 ^ 2) (2 * w.1 * w.2) (w.2 ^ 2)
  · change rationalVeroneseDet u v w ≠ 0
    rw [rationalVeroneseDet_factor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) huv) huw) hvw
  · push_cast
    dsimp only [binaryQuadraticValue] at hu
    linear_combination hu
  · push_cast
    dsimp only [binaryQuadraticValue] at hv
    linear_combination hv
  · push_cast
    dsimp only [binaryQuadraticValue] at hw
    linear_combination hw

/-- A nonzero level of a nonarithmetic real binary form contains
at most four rational points. -/
theorem rat_binary_quadratic_level_card_le_four
    (a b c r : ℝ) (hr : r ≠ 0)
    (hnonarith : ¬ RatProportionalTriple a b c)
    (S : Finset (ℚ × ℚ))
    (hS : ∀ z ∈ S, binaryQuadraticValue a b c z = r) :
    S.card ≤ 4 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨u, hu⟩ := hne
    by_cases hall : ∀ v ∈ S, rationalPairDet u v = 0
    · have hsubset : S ⊆ ({u, -u} : Finset (ℚ × ℚ)) := by
        intro v hv
        rcases same_nonzero_level_det_zero a b c r hr u v
          (hS u hu) (hS v hv) (hall v hv) with h | h <;> simp [h]
      calc
        S.card ≤ ({u, -u} : Finset (ℚ × ℚ)).card := Finset.card_le_card hsubset
        _ ≤ 2 := Finset.card_le_two
        _ ≤ 4 := by decide
    · push Not at hall
      obtain ⟨v, hv, huv⟩ := hall
      have hsubset : S ⊆ ({u, -u, v, -v} : Finset (ℚ × ℚ)) := by
        intro w hw
        by_cases huw : rationalPairDet u w = 0
        · rcases same_nonzero_level_det_zero a b c r hr u w
            (hS u hu) (hS w hw) huw with h | h <;> simp [h]
        by_cases hvw : rationalPairDet v w = 0
        · rcases same_nonzero_level_det_zero a b c r hr v w
            (hS v hv) (hS w hw) hvw with h | h <;> simp [h]
        exact False.elim (hnonarith
          (three_nonparallel_level_points_proportional a b c r u v w
            (hS u hu) (hS v hv) (hS w hw) huv huw hvw))
      exact (Finset.card_le_card hsubset).trans Finset.card_le_four
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hEmpty]

theorem int_binary_quadratic_level_card_le_four
    (a b c r : ℝ) (hr : r ≠ 0)
    (hnonarith : ¬ RatProportionalTriple a b c)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S,
      a * (z.1 : ℝ) ^ 2 +
        2 * b * (z.1 : ℝ) * (z.2 : ℝ) +
        c * (z.2 : ℝ) ^ 2 = r) :
    S.card ≤ 4 := by
  classical
  let f : ℤ × ℤ → ℚ × ℚ := fun z : ℤ × ℤ => ((z.1 : ℚ), (z.2 : ℚ))
  have hinj : Function.Injective f := by
    intro p q hpq
    have h1 : (p.1 : ℚ) = (q.1 : ℚ) := congrArg Prod.fst hpq
    have h2 : (p.2 : ℚ) = (q.2 : ℚ) := congrArg Prod.snd hpq
    apply Prod.ext
    · exact_mod_cast h1
    · exact_mod_cast h2
  have hlevels : ∀ z ∈ S.image f, binaryQuadraticValue a b c z = r := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    simpa [binaryQuadraticValue, f] using hS w hw
  have hbound :=
    rat_binary_quadratic_level_card_le_four a b c r hr hnonarith (S.image f) hlevels
  simpa only [Finset.card_image_of_injective S hinj] using hbound

/-- Finite sets avoiding the zero level have at least one form value
for every four rational vectors. -/
theorem rat_binary_quadratic_card_le_four_mul_image_card
    (a b c : ℝ) (hnonarith : ¬ RatProportionalTriple a b c)
    (S : Finset (ℚ × ℚ))
    (hnonzero : ∀ z ∈ S, binaryQuadraticValue a b c z ≠ 0) :
    S.card ≤ 4 * (S.image (binaryQuadraticValue a b c)).card := by
  classical
  refine Finset.card_le_mul_card_image S 4 ?_
  intro r hr
  obtain ⟨z, hz, hzr⟩ := Finset.mem_image.mp hr
  have hr0 : r ≠ 0 := by
    rw [← hzr]
    exact hnonzero z hz
  exact rat_binary_quadratic_level_card_le_four a b c r hr0 hnonarith
    (S.filter (fun w => binaryQuadraticValue a b c w = r))
    (fun w hw => (Finset.mem_filter.mp hw).2)

end Fleet661

namespace Fleet661

noncomputable def rationalGramVector
    (u v : EuclideanSpace ℝ (Fin 2)) (z : ℚ × ℚ) :
    EuclideanSpace ℝ (Fin 2) :=
  (z.1 : ℝ) • u + (z.2 : ℝ) • v

noncomputable def rationalGramPoint
    (o u v : EuclideanSpace ℝ (Fin 2)) (z : ℚ × ℚ) :
    EuclideanSpace ℝ (Fin 2) :=
  o + rationalGramVector u v z

noncomputable def rationalGramCloud
    (o u v : EuclideanSpace ℝ (Fin 2)) (S : Finset (ℚ × ℚ)) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact S.image (rationalGramPoint o u v)

lemma rationalGramVector_norm_sq
    (u v : EuclideanSpace ℝ (Fin 2)) (z : ℚ × ℚ) :
    ‖rationalGramVector u v z‖ ^ 2 =
      binaryQuadraticValue (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2) z := by
  dsimp only [rationalGramVector, binaryQuadraticValue]
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma rationalGramPoint_sub
    (o u v : EuclideanSpace ℝ (Fin 2)) (z w : ℚ × ℚ) :
    rationalGramPoint o u v z - rationalGramPoint o u v w =
      rationalGramVector u v (z - w) := by
  simp only [rationalGramPoint, rationalGramVector,
    Prod.fst_sub, Prod.snd_sub, Rat.cast_sub, sub_smul]
  abel

lemma rationalGramPoint_dist_sq
    (o u v : EuclideanSpace ℝ (Fin 2)) (z w : ℚ × ℚ) :
    dist (rationalGramPoint o u v z) (rationalGramPoint o u v w) ^ 2 =
      binaryQuadraticValue (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2) (z - w) := by
  rw [dist_eq_norm, rationalGramPoint_sub, rationalGramVector_norm_sq]

lemma rationalGramPoint_injective
    (o u v : EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective (rationalGramVector u v)) :
    Function.Injective (rationalGramPoint o u v) := by
  intro z w hzw
  apply hinj
  exact add_left_cancel hzw

lemma rationalGramCloud_card
    (o u v : EuclideanSpace ℝ (Fin 2)) (S : Finset (ℚ × ℚ))
    (hinj : Function.Injective (rationalGramVector u v)) :
    (rationalGramCloud o u v S).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rationalGramPoint_injective o u v hinj)

lemma crossDistanceSet_ne_zero_of_disjoint
    {X : Type*} [MetricSpace X] {A B : Finset X}
    (hAB : Disjoint A B) {r : ℝ}
    (hr : r ∈ Erdos661.crossDistanceSet A B) : r ≠ 0 := by
  classical
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  apply dist_ne_zero.mpr
  intro heq
  exact Finset.disjoint_left.mp hAB (heq ▸ hp) hq

lemma canonical_crossDistanceSet_comm
    {X : Type*} [MetricSpace X] (A B : Finset X) :
    Erdos661.crossDistanceSet A B = Erdos661.crossDistanceSet B A := by
  classical
  have hswap (C D : Finset X) {r : ℝ}
      (hr : r ∈ Erdos661.crossDistanceSet C D) :
      r ∈ Erdos661.crossDistanceSet D C := by
    obtain ⟨⟨p, q⟩, hpq, hval⟩ := Finset.mem_image.mp hr
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    exact Finset.mem_image.mpr
      ⟨(q, p), Finset.mem_product.mpr ⟨hq, hp⟩, (dist_comm q p).trans hval⟩
  ext r
  exact ⟨fun h => hswap A B h, fun h => hswap B A h⟩

/-- A nonzero Euclidean distance has at most four rational-coordinate
preimages for a nonarithmetic Gram triple. -/
lemma rationalGram_distance_fiber_card_le_four
    (o u v : EuclideanSpace ℝ (Fin 2))
    (hnonarith : ¬ RatProportionalTriple (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2))
    (p : ℚ × ℚ) (r : ℝ) (hr : r ≠ 0) (T : Finset (ℚ × ℚ)) :
    (T.filter (fun q =>
      dist (rationalGramPoint o u v p) (rationalGramPoint o u v q) = r)).card ≤ 4 := by
  classical
  let F : Finset (ℚ × ℚ) := T.filter (fun q =>
    dist (rationalGramPoint o u v p) (rationalGramPoint o u v q) = r)
  let g : ℚ × ℚ → ℚ × ℚ := fun q => p - q
  have hinjg : Function.Injective g := by
    intro q₁ q₂ hq
    change p - q₁ = p - q₂ at hq
    have hneg : -q₁ = -q₂ := add_left_cancel
      (show p + -q₁ = p + -q₂ by simpa only [sub_eq_add_neg] using hq)
    simpa only [neg_neg] using congrArg (fun z : ℚ × ℚ => -z) hneg
  have hlevels : ∀ z ∈ F.image g,
      binaryQuadraticValue (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2) z = r ^ 2 := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hqr :
        dist (rationalGramPoint o u v p) (rationalGramPoint o u v q) = r :=
      (Finset.mem_filter.mp hq).2
    calc
      binaryQuadraticValue (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2) (g q) =
          dist (rationalGramPoint o u v p) (rationalGramPoint o u v q) ^ 2 :=
        (rationalGramPoint_dist_sq o u v p q).symm
      _ = r ^ 2 := congrArg (fun t : ℝ => t ^ 2) hqr
  have hbound := rat_binary_quadratic_level_card_le_four
    (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2) (r ^ 2)
    (pow_ne_zero 2 hr) hnonarith (F.image g) hlevels
  simpa only [Finset.card_image_of_injective F hinjg] using hbound

/-- One point of the left cloud suffices to bound the size of the right cloud. -/
theorem rationalGramCloud_right_card_le_four_crossDistanceSet
    (o u v : EuclideanSpace ℝ (Fin 2)) (S T : Finset (ℚ × ℚ))
    (hinj : Function.Injective (rationalGramVector u v))
    (hnonarith : ¬ RatProportionalTriple (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2))
    (hS : S.Nonempty)
    (hdisj : Disjoint (rationalGramCloud o u v S) (rationalGramCloud o u v T)) :
    (rationalGramCloud o u v T).card ≤
      4 * (Erdos661.crossDistanceSet
        (rationalGramCloud o u v S) (rationalGramCloud o u v T)).card := by
  classical
  obtain ⟨p, hp⟩ := hS
  let f : ℚ × ℚ → ℝ := fun q =>
    dist (rationalGramPoint o u v p) (rationalGramPoint o u v q)
  have hT : T.card ≤
      4 * (Erdos661.crossDistanceSet
        (rationalGramCloud o u v S) (rationalGramCloud o u v T)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := f) ?_ 4 ?_
    · intro q hq
      exact Finset.mem_image.mpr
        ⟨(rationalGramPoint o u v p, rationalGramPoint o u v q),
          Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem (rationalGramPoint o u v) hp,
              Finset.mem_image_of_mem (rationalGramPoint o u v) hq⟩,
          rfl⟩
    · intro r hr
      exact rationalGram_distance_fiber_card_le_four o u v hnonarith p r
        (crossDistanceSet_ne_zero_of_disjoint hdisj hr) T
  simpa only [rationalGramCloud_card o u v T hinj] using hT

/-- Balanced or unbalanced disjoint rational-coordinate clouds in a common
nonarithmetic Gram plane have a linear cross-distance lower bound. -/
theorem rationalGramCloud_max_card_le_four_crossDistanceSet
    (o u v : EuclideanSpace ℝ (Fin 2)) (S T : Finset (ℚ × ℚ))
    (hinj : Function.Injective (rationalGramVector u v))
    (hnonarith : ¬ RatProportionalTriple (‖u‖ ^ 2) (inner ℝ u v) (‖v‖ ^ 2))
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hdisj : Disjoint (rationalGramCloud o u v S) (rationalGramCloud o u v T)) :
    max (rationalGramCloud o u v S).card (rationalGramCloud o u v T).card ≤
      4 * (Erdos661.crossDistanceSet
        (rationalGramCloud o u v S) (rationalGramCloud o u v T)).card := by
  apply max_le
  · have h := rationalGramCloud_right_card_le_four_crossDistanceSet
      o u v T S hinj hnonarith hT hdisj.symm
    simpa only [canonical_crossDistanceSet_comm
      (rationalGramCloud o u v T) (rationalGramCloud o u v S)] using h
  · exact rationalGramCloud_right_card_le_four_crossDistanceSet
      o u v S T hinj hnonarith hS hdisj

end Fleet661

namespace Fleet661

section TwoPinProduct

variable {R : Type*} [CommRing R]

def ringProductDistance (a b : R × R) : R :=
  (a.1 - b.1) * (a.2 - b.2)

def twoPinProductMap (b c a : R × R) : R × R :=
  (ringProductDistance a b, ringProductDistance a c)

def twoPinProductDet (b c a a' : R × R) : R :=
  (a.2 - b.2) * (a'.1 - c.1) -
    (a'.1 - b.1) * (a.2 - c.2)

noncomputable def ringProductPalette
    (A B : Finset (R × R)) : Finset R := by
  classical
  exact (A ×ˢ B).image (fun ab => ringProductDistance ab.1 ab.2)

lemma mem_ringProductPalette
    {A B : Finset (R × R)} {a b : R × R}
    (ha : a ∈ A) (hb : b ∈ B) :
    ringProductDistance a b ∈ ringProductPalette A B := by
  classical
  exact Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

lemma two_pin_product_linearization
    (b a a' : R × R)
    (h : ringProductDistance a b = ringProductDistance a' b) :
    (a.2 - b.2) * (a.1 - a'.1) +
      (a'.1 - b.1) * (a.2 - a'.2) = 0 := by
  dsimp only [ringProductDistance] at h
  linear_combination h

theorem two_pin_product_eq_of_isUnit_det
    (b c a a' : R × R)
    (hdet : IsUnit (twoPinProductDet b c a a'))
    (hb : ringProductDistance a b = ringProductDistance a' b)
    (hc : ringProductDistance a c = ringProductDistance a' c) :
    a = a' := by
  have hb' := two_pin_product_linearization b a a' hb
  have hc' := two_pin_product_linearization c a a' hc
  have hx : twoPinProductDet b c a a' * (a.1 - a'.1) = 0 := by
    dsimp only [twoPinProductDet]
    linear_combination (a'.1 - c.1) * hb' - (a'.1 - b.1) * hc'
  have hy : twoPinProductDet b c a a' * (a.2 - a'.2) = 0 := by
    dsimp only [twoPinProductDet]
    linear_combination (a.2 - b.2) * hc' - (a.2 - c.2) * hb'
  have hx0 : a.1 - a'.1 = 0 :=
    hdet.mul_left_cancel (by simpa only [mul_zero] using hx)
  have hy0 : a.2 - a'.2 = 0 :=
    hdet.mul_left_cancel (by simpa only [mul_zero] using hy)
  exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)

lemma two_pin_product_injOn
    (b c : R × R) (S : Set (R × R))
    (hdet : ∀ a ∈ S, ∀ a' ∈ S,
      IsUnit (twoPinProductDet b c a a')) :
    Set.InjOn (twoPinProductMap b c) S := by
  intro a ha a' ha' heq
  exact two_pin_product_eq_of_isUnit_det b c a a'
    (hdet a ha a' ha') (congrArg Prod.fst heq) (congrArg Prod.snd heq)

theorem two_pin_product_palette_card_bound
    (A : Finset (R × R)) (D₁ D₂ : Finset R) (b c : R × R)
    (hdet : ∀ a ∈ A, ∀ a' ∈ A,
      IsUnit (twoPinProductDet b c a a'))
    (hb : ∀ a ∈ A, ringProductDistance a b ∈ D₁)
    (hc : ∀ a ∈ A, ringProductDistance a c ∈ D₂) :
    A.card ≤ D₁.card * D₂.card := by
  classical
  calc
    A.card ≤ (D₁ ×ˢ D₂).card := by
      apply Finset.card_le_card_of_injOn (twoPinProductMap b c)
      · intro a ha
        exact Finset.mem_product.mpr ⟨hb a ha, hc a ha⟩
      · exact two_pin_product_injOn b c (A : Set (R × R)) hdet
    _ = D₁.card * D₂.card := Finset.card_product _ _

theorem two_pin_ringProductPalette_card_bound
    (A B : Finset (R × R)) (b c : R × R)
    (hb : b ∈ B) (hc : c ∈ B)
    (hdet : ∀ a ∈ A, ∀ a' ∈ A,
      IsUnit (twoPinProductDet b c a a')) :
    A.card ≤ (ringProductPalette A B).card ^ 2 := by
  simpa only [pow_two] using
    two_pin_product_palette_card_bound A
      (ringProductPalette A B) (ringProductPalette A B) b c hdet
      (fun _ ha => mem_ringProductPalette ha hb)
      (fun _ ha => mem_ringProductPalette ha hc)

lemma two_pin_product_det_unit_of_opposite_axes
    {K : Type*} [Field K] (ρ : R →+* K)
    (hunit : ∀ t : R, ρ t ≠ 0 → IsUnit t)
    (b c a a' : R × R)
    (ha₂ : ρ a.2 = 0) (ha₁' : ρ a'.1 = 0)
    (hb₁ : ρ b.1 ≠ 0) (hb₂ : ρ b.2 = 0)
    (hc₁ : ρ c.1 = 0) (hc₂ : ρ c.2 ≠ 0) :
    IsUnit (twoPinProductDet b c a a') := by
  apply hunit
  simpa only [twoPinProductDet, map_sub, map_mul,
    ha₂, ha₁', hb₂, hc₁, zero_sub, sub_zero, zero_mul, mul_zero,
    neg_mul_neg] using neg_ne_zero.mpr (mul_ne_zero hb₁ hc₂)

theorem opposite_axes_ringProductPalette_card_bound
    {K : Type*} [Field K] (ρ : R →+* K)
    (hunit : ∀ t : R, ρ t ≠ 0 → IsUnit t)
    (A B : Finset (R × R))
    (hA : ∀ a ∈ A, ρ a.1 = 0 ∧ ρ a.2 = 0)
    (b c : R × R) (hb : b ∈ B) (hc : c ∈ B)
    (hb₁ : ρ b.1 ≠ 0) (hb₂ : ρ b.2 = 0)
    (hc₁ : ρ c.1 = 0) (hc₂ : ρ c.2 ≠ 0) :
    A.card ≤ (ringProductPalette A B).card ^ 2 := by
  apply two_pin_ringProductPalette_card_bound A B b c hb hc
  intro a ha a' ha'
  exact two_pin_product_det_unit_of_opposite_axes ρ hunit b c a a'
    (hA a ha).2 (hA a' ha').1 hb₁ hb₂ hc₁ hc₂

end TwoPinProduct

/-- The reduction map from a positive prime-power level to its residue field. -/
def primePowerReduction (p e : ℕ) (he : e ≠ 0) :
    ZMod (p ^ e) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p he) (ZMod p)

lemma primePowerReduction_isUnit
    {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (t : ZMod (p ^ e))
    (ht : primePowerReduction p e he t ≠ 0) :
    IsUnit t := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective t
  have hn : (n : ZMod p) ≠ 0 := by
    simpa only [primePowerReduction, map_natCast] using ht
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp
    (Nat.pos_of_ne_zero he)).mpr
  intro hdiv
  exact hn ((ZMod.natCast_eq_zero_iff n p).mpr hdiv)

theorem prime_power_opposite_axes_palette_card_bound
    {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (A B : Finset (ZMod (p ^ e) × ZMod (p ^ e)))
    (hA : ∀ a ∈ A,
      primePowerReduction p e he a.1 = 0 ∧
      primePowerReduction p e he a.2 = 0)
    (b c : ZMod (p ^ e) × ZMod (p ^ e))
    (hb : b ∈ B) (hc : c ∈ B)
    (hb₁ : primePowerReduction p e he b.1 ≠ 0)
    (hb₂ : primePowerReduction p e he b.2 = 0)
    (hc₁ : primePowerReduction p e he c.1 = 0)
    (hc₂ : primePowerReduction p e he c.2 ≠ 0) :
    A.card ≤ (ringProductPalette A B).card ^ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  exact opposite_axes_ringProductPalette_card_bound
    (primePowerReduction p e he) (primePowerReduction_isUnit hp he)
    A B hA b c hb hc hb₁ hb₂ hc₁ hc₂

theorem prime_power_opposite_axes_palette_card_mul_bound
    {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (A B : Finset (ZMod (p ^ e) × ZMod (p ^ e)))
    (hA : ∀ a ∈ A,
      primePowerReduction p e he a.1 = 0 ∧
      primePowerReduction p e he a.2 = 0)
    (b c : ZMod (p ^ e) × ZMod (p ^ e))
    (hb : b ∈ B) (hc : c ∈ B)
    (hb₁ : primePowerReduction p e he b.1 ≠ 0)
    (hb₂ : primePowerReduction p e he b.2 = 0)
    (hc₁ : primePowerReduction p e he c.1 = 0)
    (hc₂ : primePowerReduction p e he c.2 ≠ 0) :
    A.card * B.card ≤
      (p ^ e) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcardA := prime_power_opposite_axes_palette_card_bound
    hp he A B hA b c hb hc hb₁ hb₂ hc₁ hc₂
  have hcardB : B.card ≤ (p ^ e) ^ 2 := by
    have h := Finset.card_le_card
      (show B ⊆ (Finset.univ :
        Finset (ZMod (p ^ e) × ZMod (p ^ e))) from Finset.subset_univ _)
    simpa only [Finset.card_univ, Fintype.card_prod, ZMod.card, pow_two] using h
  calc
    A.card * B.card ≤ (ringProductPalette A B).card ^ 2 * (p ^ e) ^ 2 :=
      Nat.mul_le_mul hcardA hcardB
    _ = (p ^ e) ^ 2 * (ringProductPalette A B).card ^ 2 := mul_comm _ _

end Fleet661

namespace Fleet661

section UnitProductFibers

variable {R : Type*} [CommRing R] [Fintype R]

noncomputable def leftUnitProductFiber (d : R) : Finset (R × R) := by
  classical
  exact Finset.univ.filter (fun z => IsUnit z.1 ∧ z.1 * z.2 = d)

noncomputable def rightUnitProductFiber (d : R) : Finset (R × R) := by
  classical
  exact Finset.univ.filter (fun z => IsUnit z.2 ∧ z.1 * z.2 = d)

noncomputable def unitCoordinateProductFiber (d : R) : Finset (R × R) := by
  classical
  exact leftUnitProductFiber d ∪ rightUnitProductFiber d

lemma mem_leftUnitProductFiber (d : R) (z : R × R) :
    z ∈ leftUnitProductFiber d ↔ IsUnit z.1 ∧ z.1 * z.2 = d := by
  classical
  simp only [leftUnitProductFiber, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_rightUnitProductFiber (d : R) (z : R × R) :
    z ∈ rightUnitProductFiber d ↔ IsUnit z.2 ∧ z.1 * z.2 = d := by
  classical
  simp only [rightUnitProductFiber, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_unitCoordinateProductFiber (d : R) (z : R × R) :
    z ∈ unitCoordinateProductFiber d ↔
      z.1 * z.2 = d ∧ (IsUnit z.1 ∨ IsUnit z.2) := by
  classical
  simp only [unitCoordinateProductFiber, Finset.mem_union,
    mem_leftUnitProductFiber, mem_rightUnitProductFiber]
  tauto

variable [Fintype Rˣ]

theorem leftUnitProductFiber_card (d : R) :
    (leftUnitProductFiber d).card = Fintype.card Rˣ := by
  classical
  have hcard : (Finset.univ : Finset Rˣ).card =
      (leftUnitProductFiber d).card := by
    refine Finset.card_bij
      (fun (u : Rˣ) _ => ((u : R), ((u⁻¹ : Rˣ) : R) * d)) ?_ ?_ ?_
    · intro u hu
      apply (mem_leftUnitProductFiber d _).mpr
      exact ⟨u.isUnit, by simp⟩
    · intro u hu v hv heq
      exact Units.ext (congrArg Prod.fst heq)
    · intro z hz
      obtain ⟨hzunit, hzprod⟩ := (mem_leftUnitProductFiber d z).mp hz
      obtain ⟨u, hu⟩ := hzunit
      refine ⟨u, Finset.mem_univ _, ?_⟩
      apply Prod.ext hu
      have hsolve : (u : R) * z.2 = d := by
        simpa only [hu] using hzprod
      exact ((Units.eq_inv_mul_iff_mul_eq u).mpr hsolve).symm
  simpa only [Finset.card_univ] using hcard.symm

theorem rightUnitProductFiber_card (d : R) :
    (rightUnitProductFiber d).card = Fintype.card Rˣ := by
  classical
  have hcard : (Finset.univ : Finset Rˣ).card =
      (rightUnitProductFiber d).card := by
    refine Finset.card_bij
      (fun (u : Rˣ) _ => (((u⁻¹ : Rˣ) : R) * d, (u : R))) ?_ ?_ ?_
    · intro u hu
      apply (mem_rightUnitProductFiber d _).mpr
      refine ⟨u.isUnit, ?_⟩
      change (((u⁻¹ : Rˣ) : R) * d) * (u : R) = d
      rw [mul_comm]
      simp
    · intro u hu v hv heq
      exact Units.ext (congrArg Prod.snd heq)
    · intro z hz
      obtain ⟨hzunit, hzprod⟩ := (mem_rightUnitProductFiber d z).mp hz
      obtain ⟨u, hu⟩ := hzunit
      refine ⟨u, Finset.mem_univ _, ?_⟩
      apply Prod.ext _ hu
      have hsolve : (u : R) * z.1 = d := by
        simpa only [hu, mul_comm] using hzprod
      exact ((Units.eq_inv_mul_iff_mul_eq u).mpr hsolve).symm
  simpa only [Finset.card_univ] using hcard.symm

theorem unitCoordinateProductFiber_card_of_isUnit
    (d : R) (hd : IsUnit d) :
    (unitCoordinateProductFiber d).card = Fintype.card Rˣ := by
  classical
  have hsub : rightUnitProductFiber d ⊆ leftUnitProductFiber d := by
    intro z hz
    obtain ⟨hzunit, hzprod⟩ := (mem_rightUnitProductFiber d z).mp hz
    have hprod : IsUnit (z.1 * z.2) := by
      rw [hzprod]
      exact hd
    exact (mem_leftUnitProductFiber d z).mpr
      ⟨((Commute.all z.1 z.2).isUnit_mul_iff.mp hprod).1, hzprod⟩
  rw [unitCoordinateProductFiber, Finset.union_eq_left.mpr hsub]
  exact leftUnitProductFiber_card d

theorem unitCoordinateProductFiber_card_of_not_isUnit
    (d : R) (hd : ¬ IsUnit d) :
    (unitCoordinateProductFiber d).card = 2 * Fintype.card Rˣ := by
  classical
  have hdisjoint : Disjoint
      (leftUnitProductFiber d) (rightUnitProductFiber d) := by
    apply Finset.disjoint_left.mpr
    intro z hzL hzR
    obtain ⟨hz₁, hzprod⟩ := (mem_leftUnitProductFiber d z).mp hzL
    have hz₂ := ((mem_rightUnitProductFiber d z).mp hzR).1
    apply hd
    rw [← hzprod]
    exact hz₁.mul hz₂
  rw [unitCoordinateProductFiber, Finset.card_union_of_disjoint hdisjoint,
    leftUnitProductFiber_card, rightUnitProductFiber_card, two_mul]

theorem unitCoordinateProductFiber_card (d : R) :
    (unitCoordinateProductFiber d).card =
      if IsUnit d then Fintype.card Rˣ else 2 * Fintype.card Rˣ := by
  classical
  by_cases hd : IsUnit d
  · simpa only [if_pos hd] using unitCoordinateProductFiber_card_of_isUnit d hd
  · simpa only [if_neg hd] using unitCoordinateProductFiber_card_of_not_isUnit d hd

theorem unit_coordinate_product_subset_card_bound
    (S : Finset (R × R)) (d : R)
    (hS : ∀ z ∈ S, z.1 * z.2 = d ∧ (IsUnit z.1 ∨ IsUnit z.2)) :
    S.card ≤ if IsUnit d then Fintype.card Rˣ else 2 * Fintype.card Rˣ := by
  classical
  calc
    S.card ≤ (unitCoordinateProductFiber d).card := by
      apply Finset.card_le_card
      intro z hz
      exact (mem_unitCoordinateProductFiber d z).mpr (hS z hz)
    _ = _ := unitCoordinateProductFiber_card d

end UnitProductFibers

theorem zmod_unitCoordinateProductFiber_card
    (n : ℕ) [NeZero n] (d : ZMod n) :
    (unitCoordinateProductFiber d).card =
      if IsUnit d then n.totient else 2 * n.totient := by
  classical
  rw [unitCoordinateProductFiber_card, ZMod.card_units_eq_totient]

theorem prime_power_unitCoordinateProductFiber_card
    {p e : ℕ} [Fact p.Prime] [NeZero (p ^ e)] (he : 0 < e)
    (d : ZMod (p ^ e)) :
    (unitCoordinateProductFiber d).card =
      if IsUnit d then p ^ (e - 1) * (p - 1)
      else 2 * (p ^ (e - 1) * (p - 1)) := by
  classical
  rw [zmod_unitCoordinateProductFiber_card,
    Nat.totient_prime_pow (Fact.out : p.Prime) he]

end Fleet661

namespace Fleet661

section ProductSlicing

variable {R : Type*} [CommRing R]

lemma ring_product_eq_of_fst_eq_of_isUnit
    (a a' b : R × R)
    (hfst : a.1 = a'.1)
    (hunit : IsUnit (a.1 - b.1))
    (hprod : ringProductDistance a b = ringProductDistance a' b) :
    a = a' := by
  have hmul : (a.1 - b.1) * (a.2 - b.2) =
      (a.1 - b.1) * (a'.2 - b.2) := by
    simpa only [ringProductDistance, ← hfst] using hprod
  have hsub : a.2 - b.2 = a'.2 - b.2 :=
    hunit.mul_left_cancel hmul
  have hsnd : a.2 = a'.2 := by
    simpa only [sub_add_cancel] using
      congrArg (fun z : R => z + b.2) hsub
  exact Prod.ext hfst hsnd

/-- Record the first coordinate alongside a product value. This avoids
summing fibers and allows an arbitrary restricted palette D. -/
theorem ring_product_card_le_fst_set_mul_of_pins
    (A : Finset (R × R)) (S D : Finset R) (pin : R → R × R)
    (hS : ∀ a ∈ A, a.1 ∈ S)
    (hunit : ∀ a ∈ A, IsUnit (a.1 - (pin a.1).1))
    (hD : ∀ a ∈ A, ringProductDistance a (pin a.1) ∈ D) :
    A.card ≤ S.card * D.card := by
  classical
  calc
    A.card ≤ (S ×ˢ D).card := by
      apply Finset.card_le_card_of_injOn
        (fun a : R × R => (a.1, ringProductDistance a (pin a.1)))
      · intro a ha
        exact Finset.mem_product.mpr ⟨hS a ha, hD a ha⟩
      · intro a ha a' _ h
        have hfst : a.1 = a'.1 := congrArg Prod.fst h
        have hprod : ringProductDistance a (pin a.1) =
            ringProductDistance a' (pin a'.1) := congrArg Prod.snd h
        have hprod' : ringProductDistance a (pin a.1) =
            ringProductDistance a' (pin a.1) := by
          simpa only [← hfst] using hprod
        exact ring_product_eq_of_fst_eq_of_isUnit a a' (pin a.1)
          hfst (hunit a ha) hprod'
    _ = S.card * D.card := Finset.card_product _ _

variable [DecidableEq R]

theorem ring_product_vertical_fiber_card_le
    (A : Finset (R × R)) (D : Finset R) (x : R) (b : R × R)
    (hunit : IsUnit (x - b.1))
    (hD : ∀ a ∈ A, ringProductDistance a b ∈ D) :
    (A.filter (fun a => a.1 = x)).card ≤ D.card := by
  classical
  apply Finset.card_le_card_of_injOn
    (fun a : R × R => ringProductDistance a b)
  · intro a ha
    exact hD a (Finset.mem_filter.mp ha).1
  · intro a ha a' ha' hprod
    have hax : a.1 = x := (Finset.mem_filter.mp ha).2
    have ha'x : a'.1 = x := (Finset.mem_filter.mp ha').2
    have hu : IsUnit (a.1 - b.1) := by
      simpa only [hax] using hunit
    exact ring_product_eq_of_fst_eq_of_isUnit a a' b
      (hax.trans ha'x.symm) hu hprod

theorem ringProductPalette_vertical_fiber_card_le
    (A B : Finset (R × R)) (x : R) (b : R × R)
    (hb : b ∈ B) (hunit : IsUnit (x - b.1)) :
    (A.filter (fun a => a.1 = x)).card ≤
      (ringProductPalette A B).card := by
  apply ring_product_vertical_fiber_card_le A
    (ringProductPalette A B) x b hunit
  intro a ha
  exact mem_ringProductPalette ha hb

/-- A different pin may be chosen for each allowed first coordinate. -/
theorem ringProductPalette_card_le_fst_set_mul
    (A B : Finset (R × R)) (S : Finset R)
    (hS : ∀ a ∈ A, a.1 ∈ S)
    (hwitness : ∀ x ∈ S, ∃ b ∈ B, IsUnit (x - b.1)) :
    A.card ≤ S.card * (ringProductPalette A B).card := by
  classical
  let pin : R → R × R := fun x =>
    if hx : x ∈ S then Classical.choose (hwitness x hx) else (0, 0)
  have hpin (x : R) (hx : x ∈ S) :
      pin x ∈ B ∧ IsUnit (x - (pin x).1) := by
    dsimp only [pin]
    rw [dif_pos hx]
    exact Classical.choose_spec (hwitness x hx)
  apply ring_product_card_le_fst_set_mul_of_pins A S
    (ringProductPalette A B) pin hS
  · intro a ha
    exact (hpin a.1 (hS a ha)).2
  · intro a ha
    exact mem_ringProductPalette ha (hpin a.1 (hS a ha)).1

variable [Fintype R]

theorem ringProductPalette_card_le_of_fst_witnesses
    (A B : Finset (R × R))
    (hwitness : ∀ a ∈ A, ∃ b ∈ B, IsUnit (a.1 - b.1)) :
    A.card ≤ Fintype.card R * (ringProductPalette A B).card := by
  classical
  have hS : ∀ a ∈ A, a.1 ∈ A.image Prod.fst := by
    intro a ha
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hW : ∀ x ∈ A.image Prod.fst,
      ∃ b ∈ B, IsUnit (x - b.1) := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hu⟩ := hwitness a ha
    exact ⟨b, hb, by simpa only [hax] using hu⟩
  have hcard : (A.image Prod.fst).card ≤ Fintype.card R := by
    have h := Finset.card_le_card
      (show A.image Prod.fst ⊆ (Finset.univ : Finset R)
        from Finset.subset_univ _)
    simpa only [Finset.card_univ] using h
  calc
    A.card ≤ (A.image Prod.fst).card *
        (ringProductPalette A B).card :=
      ringProductPalette_card_le_fst_set_mul A B
        (A.image Prod.fst) hS hW
    _ ≤ Fintype.card R * (ringProductPalette A B).card :=
      Nat.mul_le_mul_right _ hcard

end ProductSlicing

section ResidueSlicing

variable {R F : Type*} [CommRing R] [Field F]
variable [DecidableEq R] [DecidableEq F]

lemma exists_fst_unit_witness_of_residue_image_card
    (ρ : R →+* F)
    (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (B : Finset (R × R))
    (hB : 2 ≤ (B.image (fun b => ρ b.1)).card)
    (x : R) :
    ∃ b ∈ B, IsUnit (x - b.1) := by
  classical
  obtain ⟨r, hr, hne⟩ :=
    Finset.exists_mem_ne (by omega :
      1 < (B.image (fun b => ρ b.1)).card) (ρ x)
  obtain ⟨b, hb, hbr⟩ := Finset.mem_image.mp hr
  refine ⟨b, hb, hunit _ ?_⟩
  rw [map_sub]
  apply sub_ne_zero.mpr
  intro h
  exact hne (hbr.symm.trans h.symm)

variable [Fintype R]

theorem ringProductPalette_card_le_of_two_fst_residues
    (ρ : R →+* F)
    (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (A B : Finset (R × R))
    (hB : 2 ≤ (B.image (fun b => ρ b.1)).card) :
    A.card ≤ Fintype.card R * (ringProductPalette A B).card := by
  apply ringProductPalette_card_le_of_fst_witnesses A B
  intro a _
  exact exists_fst_unit_witness_of_residue_image_card ρ hunit B hB a.1

/-- A strip bound with an arbitrary chosen output palette. -/
theorem ring_product_residue_strip_card_le
    (ρ : R →+* F)
    (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (A : Finset (R × R)) (D : Finset R)
    (r : F) (b : R × R)
    (hA : ∀ a ∈ A, ρ a.1 = r)
    (hb : ρ b.1 ≠ r)
    (hD : ∀ a ∈ A, ringProductDistance a b ∈ D) :
    A.card ≤ (Finset.univ.filter (fun x : R => ρ x = r)).card *
      D.card := by
  classical
  apply ring_product_card_le_fst_set_mul_of_pins A
    (Finset.univ.filter (fun x : R => ρ x = r)) D (fun _ => b)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA a ha⟩
  · intro a ha
    apply hunit
    rw [map_sub, hA a ha]
    exact sub_ne_zero.mpr (Ne.symm hb)
  · exact hD

theorem ringProductPalette_residue_strip_card_le
    (ρ : R →+* F)
    (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (A B : Finset (R × R)) (r : F) (b : R × R)
    (hA : ∀ a ∈ A, ρ a.1 = r)
    (hb : b ∈ B) (hbr : ρ b.1 ≠ r) :
    A.card ≤ (Finset.univ.filter (fun x : R => ρ x = r)).card *
      (ringProductPalette A B).card := by
  apply ring_product_residue_strip_card_le ρ hunit A
    (ringProductPalette A B) r b hA hbr
  intro a ha
  exact mem_ringProductPalette ha hb

/-- A unit-valued pin uses only palette values with nonzero residue.
This is the a <= q*u estimate in the universal prime-power induction. -/
theorem ringProductPalette_point_fiber_unit_palette_card_le
    (ρ : R →+* F)
    (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (A B : Finset (R × R))
    (hA : ∀ a ∈ A, ρ a.1 = 0 ∧ ρ a.2 = 0)
    (b : R × R) (hb : b ∈ B)
    (hb₁ : ρ b.1 ≠ 0) (hb₂ : ρ b.2 ≠ 0) :
    A.card ≤ (Finset.univ.filter (fun x : R => ρ x = 0)).card *
      ((ringProductPalette A B).filter (fun d => ρ d ≠ 0)).card := by
  classical
  apply ring_product_residue_strip_card_le ρ hunit A
    ((ringProductPalette A B).filter (fun d => ρ d ≠ 0))
    0 b (fun a ha => (hA a ha).1) hb₁
  intro a ha
  apply Finset.mem_filter.mpr
  refine ⟨mem_ringProductPalette ha hb, ?_⟩
  simpa only [ringProductDistance, map_mul, map_sub,
    (hA a ha).1, (hA a ha).2, zero_sub, neg_mul_neg] using
    mul_ne_zero hb₁ hb₂

end ResidueSlicing

section ProjectionClassification

lemma finset_image_large_or_constant
    {α β : Type*} [DecidableEq β] [Nonempty β]
    (A : Finset α) (f : α → β) :
    2 ≤ (A.image f).card ∨ ∃ r, ∀ a ∈ A, f a = r := by
  classical
  by_cases h : 2 ≤ (A.image f).card
  · exact Or.inl h
  · right
    have hcard : (A.image f).card ≤ 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
    refine ⟨r, ?_⟩
    intro a ha
    exact Finset.mem_singleton.mp
      (hr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))

/-- Once both rich-projection cases fail, a mask is in a point fiber
or the two masks occupy crossed coordinate strips. Empty masks are allowed. -/
theorem product_residue_projection_classification
    {R F : Type*} [CommRing R] [Field F] [DecidableEq F]
    (ρ : R →+* F) (A B : Finset (R × R))
    (hfst : ¬ (2 ≤ (A.image (fun a => ρ a.1)).card ∧
      2 ≤ (B.image (fun b => ρ b.1)).card))
    (hsnd : ¬ (2 ≤ (A.image (fun a => ρ a.2)).card ∧
      2 ≤ (B.image (fun b => ρ b.2)).card)) :
    (∃ r s, ∀ a ∈ A, ρ a.1 = r ∧ ρ a.2 = s) ∨
    (∃ r s, ∀ b ∈ B, ρ b.1 = r ∧ ρ b.2 = s) ∨
    (∃ r s, (∀ a ∈ A, ρ a.1 = r) ∧
      (∀ b ∈ B, ρ b.2 = s)) ∨
    (∃ r s, (∀ b ∈ B, ρ b.1 = r) ∧
      (∀ a ∈ A, ρ a.2 = s)) := by
  classical
  have hfirst :
      (∃ r, ∀ a ∈ A, ρ a.1 = r) ∨
      (∃ r, ∀ b ∈ B, ρ b.1 = r) := by
    rcases finset_image_large_or_constant A (fun a => ρ a.1) with hA | hA
    · rcases finset_image_large_or_constant B (fun b => ρ b.1) with hB | hB
      · exact (hfst ⟨hA, hB⟩).elim
      · exact Or.inr hB
    · exact Or.inl hA
  have hsecond :
      (∃ s, ∀ a ∈ A, ρ a.2 = s) ∨
      (∃ s, ∀ b ∈ B, ρ b.2 = s) := by
    rcases finset_image_large_or_constant A (fun a => ρ a.2) with hA | hA
    · rcases finset_image_large_or_constant B (fun b => ρ b.2) with hB | hB
      · exact (hsnd ⟨hA, hB⟩).elim
      · exact Or.inr hB
    · exact Or.inl hA
  rcases hfirst with ⟨r, hAr⟩ | ⟨r, hBr⟩
  · rcases hsecond with ⟨s, hAs⟩ | ⟨s, hBs⟩
    · exact Or.inl ⟨r, s, fun a ha => ⟨hAr a ha, hAs a ha⟩⟩
    · exact Or.inr (Or.inr (Or.inl ⟨r, s, hAr, hBs⟩))
  · rcases hsecond with ⟨s, hAs⟩ | ⟨s, hBs⟩
    · exact Or.inr (Or.inr (Or.inr ⟨r, s, hBr, hAs⟩))
    · exact Or.inr (Or.inl ⟨r, s, fun b hb => ⟨hBr b hb, hBs b hb⟩⟩)

end ProjectionClassification

end Fleet661
