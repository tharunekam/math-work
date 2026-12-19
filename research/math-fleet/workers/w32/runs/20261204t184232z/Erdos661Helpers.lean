import FormalConjectures.ErdosProblems.«661»
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Fintype.Card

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
  let : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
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
  let : Fact p.Prime := ⟨hp⟩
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
  let : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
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

lemma mem_ringProductPalette_iff
    {R : Type*} [CommRing R]
    {A B : Finset (R × R)} {d : R} :
    d ∈ ringProductPalette A B ↔
      ∃ a ∈ A, ∃ b ∈ B, ringProductDistance a b = d := by
  classical
  constructor
  · intro hd
    obtain ⟨ab, hab, hval⟩ := Finset.mem_image.mp hd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨ab.1, ha, ab.2, hb, hval⟩
  · rintro ⟨a, ha, b, hb, hval⟩
    exact Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hval⟩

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

theorem unitCoordinateProductFiber_card (d : R) [Decidable (IsUnit d)] :
    (unitCoordinateProductFiber d).card =
      if IsUnit d then Fintype.card Rˣ else 2 * Fintype.card Rˣ := by
  classical
  by_cases hd : IsUnit d
  · simpa only [if_pos hd] using unitCoordinateProductFiber_card_of_isUnit d hd
  · simpa only [if_neg hd] using unitCoordinateProductFiber_card_of_not_isUnit d hd

theorem unit_coordinate_product_subset_card_bound
    (S : Finset (R × R)) (d : R) [Decidable (IsUnit d)]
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
        have hfst := congrArg (Prod.fst : R × R → R) h
        change a.1 = a'.1 at hfst
        have hprod := congrArg (Prod.snd : R × R → R) h
        change ringProductDistance a (pin a.1) =
            ringProductDistance a' (pin a'.1) at hprod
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

omit [DecidableEq R] in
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

omit [DecidableEq R] in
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

omit [DecidableEq R] in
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

omit [DecidableEq R] in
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

namespace Fleet661

theorem unit_coordinate_product_palette_card_bound
    {R : Type*} [CommRing R] [Fintype R] [Fintype Rˣ]
    [DecidablePred (IsUnit : R → Prop)]
    (B : Finset (R × R)) (D : Finset R)
    (hB : ∀ z ∈ B, IsUnit z.1 ∨ IsUnit z.2)
    (hD : ∀ z ∈ B, z.1 * z.2 ∈ D) :
    B.card ≤ Fintype.card Rˣ *
      ((D.filter IsUnit).card +
        2 * (D.filter (fun d => ¬ IsUnit d)).card) := by
  classical
  have hfiber (d : R) :
      (B.filter (fun z => z.1 * z.2 = d)).card ≤
        if IsUnit d then Fintype.card Rˣ else 2 * Fintype.card Rˣ := by
    apply unit_coordinate_product_subset_card_bound
    intro z hz
    obtain ⟨hzB, hzprod⟩ := Finset.mem_filter.mp hz
    exact ⟨hzprod, hB z hzB⟩
  calc
    B.card = ∑ d ∈ D,
        (B.filter (fun z => z.1 * z.2 = d)).card :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun z : R × R => z.1 * z.2) (s := B) (t := D) hD
    _ ≤ ∑ d ∈ D,
        if IsUnit d then Fintype.card Rˣ else 2 * Fintype.card Rˣ := by
      apply Finset.sum_le_sum
      intro d hd
      exact hfiber d
    _ = Fintype.card Rˣ *
        ((D.filter IsUnit).card +
          2 * (D.filter (fun d => ¬ IsUnit d)).card) := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, Nat.nsmul_eq_mul]
      ring

theorem unit_coordinate_product_palette_card_bound_total
    {R : Type*} [CommRing R] [Fintype R] [Fintype Rˣ]
    [DecidablePred (IsUnit : R → Prop)]
    (B : Finset (R × R)) (D : Finset R)
    (hB : ∀ z ∈ B, IsUnit z.1 ∨ IsUnit z.2)
    (hD : ∀ z ∈ B, z.1 * z.2 ∈ D) :
    B.card ≤ Fintype.card Rˣ *
      (D.card + (D.filter (fun d => ¬ IsUnit d)).card) := by
  have hpartition :
      (D.filter IsUnit).card +
        (D.filter (fun d => ¬ IsUnit d)).card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (IsUnit : R → Prop)
  have hweight :
      (D.filter IsUnit).card +
        2 * (D.filter (fun d => ¬ IsUnit d)).card =
          D.card + (D.filter (fun d => ¬ IsUnit d)).card := by
    omega
  calc
    B.card ≤ Fintype.card Rˣ *
        ((D.filter IsUnit).card +
          2 * (D.filter (fun d => ¬ IsUnit d)).card) :=
      unit_coordinate_product_palette_card_bound B D hB hD
    _ = Fintype.card Rˣ *
        (D.card + (D.filter (fun d => ¬ IsUnit d)).card) := by
      rw [hweight]

theorem point_fiber_palette_arithmetic
    (a b bIn bOut M p q k u m s : ℕ)
    (hp : 2 ≤ p)
    (hM : M = p * q)
    (hb : b = bIn + bOut)
    (hk : k = u + m)
    (hinside : a * bIn ≤ M ^ 2 * s ^ 2)
    (ha : a ≤ q * u)
    (houtside : bOut ≤ (p - 1) * q * (u + 2 * m))
    (hs : s ≤ m) :
    a * b ≤ M ^ 2 * k ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  have hq : q ≤ M := by
    calc
      q = 1 * q := by simp only [one_mul]
      _ ≤ p * q := Nat.mul_le_mul_right q hp1
      _ = M := hM.symm
  have hunitCount : (p - 1) * q ≤ M := by
    calc
      (p - 1) * q ≤ p * q :=
        Nat.mul_le_mul_right q (Nat.sub_le p 1)
      _ = M := hM.symm
  have ha' : a ≤ M * u :=
    ha.trans (Nat.mul_le_mul_right u hq)
  have houtside' : bOut ≤ M * (u + 2 * m) :=
    houtside.trans (Nat.mul_le_mul_right (u + 2 * m) hunitCount)
  have hproductOutside :
      a * bOut ≤ M ^ 2 * (u ^ 2 + 2 * u * m) := by
    calc
      a * bOut ≤ (M * u) * (M * (u + 2 * m)) :=
        Nat.mul_le_mul ha' houtside'
      _ = M ^ 2 * (u ^ 2 + 2 * u * m) := by ring
  have hs2 : s ^ 2 ≤ m ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hs hs
  calc
    a * b = a * bIn + a * bOut := by rw [hb, mul_add]
    _ ≤ M ^ 2 * s ^ 2 + M ^ 2 * (u ^ 2 + 2 * u * m) :=
      Nat.add_le_add hinside hproductOutside
    _ ≤ M ^ 2 * m ^ 2 + M ^ 2 * (u ^ 2 + 2 * u * m) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (M ^ 2) hs2) _
    _ = M ^ 2 * k ^ 2 := by
      rw [hk]
      ring

end Fleet661

namespace Fleet661

section ProductDistanceSymmetries

variable {R : Type*} [CommRing R]

lemma ringProductDistance_symm (a b : R × R) :
    ringProductDistance a b = ringProductDistance b a := by
  dsimp only [ringProductDistance]
  ring

lemma ringProductDistance_swap (a b : R × R) :
    ringProductDistance a.swap b.swap = ringProductDistance a b := by
  simp only [ringProductDistance, Prod.fst_swap, Prod.snd_swap]
  ring

lemma ringProductDistance_add_right (a b t : R × R) :
    ringProductDistance (a + t) (b + t) = ringProductDistance a b := by
  simp only [ringProductDistance, Prod.fst_add, Prod.snd_add]
  ring

lemma ringProductDistance_sub_right (a b t : R × R) :
    ringProductDistance (a - t) (b - t) = ringProductDistance a b := by
  simp only [ringProductDistance, Prod.fst_sub, Prod.snd_sub]
  ring

theorem ringProductPalette_comm (A B : Finset (R × R)) :
    ringProductPalette A B = ringProductPalette B A := by
  classical
  have hsub (X Y : Finset (R × R)) :
      ringProductPalette X Y ⊆ ringProductPalette Y X := by
    intro d hd
    obtain ⟨a, ha, b, hb, hval⟩ := mem_ringProductPalette_iff.mp hd
    exact mem_ringProductPalette_iff.mpr
      ⟨b, hb, a, ha, (ringProductDistance_symm a b).symm.trans hval⟩
  ext d
  exact ⟨fun hd => hsub A B hd, fun hd => hsub B A hd⟩

end ProductDistanceSymmetries

section ProductPaletteImages

variable {R : Type*} [CommRing R] [DecidableEq R]

theorem ringProductPalette_image_of_distance_preserving
    (A B : Finset (R × R)) (f : R × R → R × R)
    (hf : ∀ a b, ringProductDistance (f a) (f b) = ringProductDistance a b) :
    ringProductPalette (A.image f) (B.image f) = ringProductPalette A B := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨a', ha', b', hb', hval⟩ := mem_ringProductPalette_iff.mp hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    exact mem_ringProductPalette_iff.mpr
      ⟨a, ha, b, hb, (hf a b).symm.trans hval⟩
  · intro hd
    obtain ⟨a, ha, b, hb, hval⟩ := mem_ringProductPalette_iff.mp hd
    exact mem_ringProductPalette_iff.mpr
      ⟨f a, Finset.mem_image_of_mem f ha,
        f b, Finset.mem_image_of_mem f hb, (hf a b).trans hval⟩

theorem ringProductPalette_swap (A B : Finset (R × R)) :
    ringProductPalette (A.image Prod.swap) (B.image Prod.swap) =
      ringProductPalette A B :=
  ringProductPalette_image_of_distance_preserving A B Prod.swap
    ringProductDistance_swap

theorem ringProductPalette_add_right
    (A B : Finset (R × R)) (t : R × R) :
    ringProductPalette
        (A.image (fun z : R × R => z + t))
        (B.image (fun z : R × R => z + t)) =
      ringProductPalette A B :=
  ringProductPalette_image_of_distance_preserving A B
    (fun z : R × R => z + t)
    (fun a b => ringProductDistance_add_right a b t)

theorem ringProductPalette_sub_right
    (A B : Finset (R × R)) (t : R × R) :
    ringProductPalette
        (A.image (fun z : R × R => z - t))
        (B.image (fun z : R × R => z - t)) =
      ringProductPalette A B :=
  ringProductPalette_image_of_distance_preserving A B
    (fun z : R × R => z - t)
    (fun a b => ringProductDistance_sub_right a b t)

omit [CommRing R] in
lemma ringPoint_swap_image_card (A : Finset (R × R)) :
    (A.image Prod.swap).card = A.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  simpa only [Prod.swap_swap] using congrArg Prod.swap hab

lemma ringPoint_add_image_card (A : Finset (R × R)) (t : R × R) :
    (A.image (fun z : R × R => z + t)).card = A.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact add_right_cancel hab

lemma ringPoint_sub_image_card (A : Finset (R × R)) (t : R × R) :
    (A.image (fun z : R × R => z - t)).card = A.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  simpa only [sub_add_cancel] using
    congrArg (fun z : R × R => z + t) hab

lemma zero_mem_ringPoint_sub_image
    (A : Finset (R × R)) (a₀ : R × R) (ha₀ : a₀ ∈ A) :
    (0 : R × R) ∈ A.image (fun z : R × R => z - a₀) := by
  exact Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩

lemma residue_zero_of_ringPoint_sub_image
    {K : Type*} [CommRing K] (ρ : R →+* K)
    (A : Finset (R × R)) (a₀ : R × R)
    (hA : ∀ a ∈ A, ρ a.1 = ρ a₀.1 ∧ ρ a.2 = ρ a₀.2) :
    ∀ z ∈ A.image (fun a : R × R => a - a₀),
      ρ z.1 = 0 ∧ ρ z.2 = 0 := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  constructor
  · rw [Prod.fst_sub, map_sub, (hA a ha).1, sub_self]
  · rw [Prod.snd_sub, map_sub, (hA a ha).2, sub_self]

theorem normalize_residue_point_fiber
    {K : Type*} [CommRing K] (ρ : R →+* K) (r : K × K)
    (A B : Finset (R × R)) (a₀ : R × R) (ha₀ : a₀ ∈ A)
    (hA : ∀ a ∈ A, ρ a.1 = r.1 ∧ ρ a.2 = r.2) :
    let A' := A.image (fun z : R × R => z - a₀)
    let B' := B.image (fun z : R × R => z - a₀)
    (0 : R × R) ∈ A' ∧
      (∀ z ∈ A', ρ z.1 = 0 ∧ ρ z.2 = 0) ∧
      A'.card = A.card ∧
      B'.card = B.card ∧
      ringProductPalette A' B' = ringProductPalette A B := by
  dsimp only
  refine ⟨zero_mem_ringPoint_sub_image A a₀ ha₀, ?_,
    ringPoint_sub_image_card A a₀, ringPoint_sub_image_card B a₀,
    ringProductPalette_sub_right A B a₀⟩
  apply residue_zero_of_ringPoint_sub_image ρ A a₀
  intro a ha
  exact ⟨(hA a ha).1.trans (hA a₀ ha₀).1.symm,
    (hA a ha).2.trans (hA a₀ ha₀).2.symm⟩

end ProductPaletteImages

lemma ringProductPalette_eq_crossProducts
    (n : ℕ) [Fact n.Prime] (A B : Finset (ZMod n × ZMod n)) :
    ringProductPalette A B = crossProducts A B := by
  classical
  ext d
  simp [ringProductPalette, ringProductDistance, crossProducts]

end Fleet661

namespace Fleet661

def zmodProductReductionLeft (d n : ℕ) :
    ZMod (d * n) →+* ZMod d :=
  ZMod.castHom ⟨n, rfl⟩ (ZMod d)

def zmodProductReductionRight (d n : ℕ) :
    ZMod (d * n) →+* ZMod n :=
  ZMod.castHom ⟨d, Nat.mul_comm d n⟩ (ZMod n)

/-- Multiplication by d embeds residues modulo n into residues modulo d*n. -/
def zmodScale (d n : ℕ) : ZMod n →+ ZMod (d * n) :=
  ZMod.lift n ⟨{
    toFun := fun z : ℤ => (d : ZMod (d * n)) * (z : ZMod (d * n))
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Int.cast_add, mul_add]
  }, by
    change (d : ZMod (d * n)) * ((n : ℤ) : ZMod (d * n)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

@[simp]
lemma zmodScale_intCast (d n : ℕ) (z : ℤ) :
    zmodScale d n (z : ZMod n) =
      (d : ZMod (d * n)) * (z : ZMod (d * n)) := by
  simp only [zmodScale, ZMod.lift_coe]
  rfl

theorem zmodScale_injective (d n : ℕ) [NeZero d] :
    Function.Injective (zmodScale d n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mpr
  have hz : (((d : ℤ) * z : ℤ) : ZMod (d * n)) = 0 := by
    simpa only [zmodScale_intCast, Int.cast_mul, Int.cast_natCast] using hx
  have hdvd : ((d * n : ℕ) : ℤ) ∣ (d : ℤ) * z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) * z) (d * n)).mp hz
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, ?_⟩
  apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast (NeZero.ne d))
  simpa only [Nat.cast_mul, mul_assoc] using ht

@[simp]
lemma zmodProductReductionLeft_scale (d n : ℕ) (x : ZMod n) :
    zmodProductReductionLeft d n (zmodScale d n x) = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [zmodScale_intCast, map_mul, map_natCast, map_intCast,
    ZMod.natCast_self, zero_mul]

lemma exists_zmodScale_of_reduction_zero (d n : ℕ)
    (x : ZMod (d * n))
    (hx : zmodProductReductionLeft d n x = 0) :
    ∃ y : ZMod n, zmodScale d n y = x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have hz : (z : ZMod d) = 0 := by
    simpa only [map_intCast] using hx
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z d).mp hz
  refine ⟨(t : ZMod n), ?_⟩
  rw [zmodScale_intCast, ht]
  simp only [Int.cast_mul, Int.cast_natCast]

noncomputable def zmodScaleDiv (d n : ℕ) (x : ZMod (d * n)) : ZMod n := by
  classical
  exact if hx : zmodProductReductionLeft d n x = 0
    then Classical.choose (exists_zmodScale_of_reduction_zero d n x hx)
    else 0

lemma zmodScale_scaleDiv (d n : ℕ) (x : ZMod (d * n))
    (hx : zmodProductReductionLeft d n x = 0) :
    zmodScale d n (zmodScaleDiv d n x) = x := by
  classical
  unfold zmodScaleDiv
  rw [dif_pos hx]
  exact Classical.choose_spec (exists_zmodScale_of_reduction_zero d n x hx)

@[simp]
lemma zmodScaleDiv_scale (d n : ℕ) [NeZero d] (x : ZMod n) :
    zmodScaleDiv d n (zmodScale d n x) = x := by
  apply zmodScale_injective d n
  exact zmodScale_scaleDiv d n (zmodScale d n x)
    (zmodProductReductionLeft_scale d n x)

noncomputable def zmodScaleKernelEquiv (d n : ℕ) [NeZero d] :
    ZMod n ≃ {x : ZMod (d * n) // zmodProductReductionLeft d n x = 0} where
  toFun x := ⟨zmodScale d n x, zmodProductReductionLeft_scale d n x⟩
  invFun x := zmodScaleDiv d n x.1
  left_inv x := zmodScaleDiv_scale d n x
  right_inv x := by
    apply Subtype.ext
    exact zmodScale_scaleDiv d n x.1 x.2

theorem zmodProductReductionLeft_kernel_card
    (d n : ℕ) [NeZero d] [NeZero n] [NeZero (d * n)] :
    (Finset.univ.filter
      (fun x : ZMod (d * n) => zmodProductReductionLeft d n x = 0)).card = n := by
  classical
  have h := Fintype.card_congr (zmodScaleKernelEquiv d n)
  simpa only [Fintype.card_subtype, ZMod.card] using h.symm

/-- Compatibility between multiplication upstairs and reduction downstairs. -/
lemma zmodScale_mul_reduction_right (d n : ℕ)
    (x : ZMod (d * n)) (y : ZMod n) :
    zmodScale d n (zmodProductReductionRight d n x * y) =
      x * zmodScale d n y := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast]
  have hij : (i : ZMod n) * (j : ZMod n) = ((i * j : ℤ) : ZMod n) :=
    (Int.cast_mul i j).symm
  rw [hij, zmodScale_intCast, zmodScale_intCast, Int.cast_mul]
  ring

lemma zmod_finEquiv_val (n : ℕ) [NeZero n] (x : Fin n) :
    (ZMod.finEquiv n x).val = x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

lemma zmod_finEquiv_symm_val (n : ℕ) [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

def zmodProductDigits (d n : ℕ) [NeZero n] [NeZero (d * n)] :
    ZMod (d * n) ≃ Fin d × ZMod n :=
  (((ZMod.finEquiv (d * n)).symm.toEquiv).trans
    (finProdFinEquiv.symm : Fin (d * n) ≃ Fin d × Fin n)).trans
      (Equiv.prodCongr (Equiv.refl (Fin d)) (ZMod.finEquiv n).toEquiv)

@[simp]
lemma zmodProductDigits_snd (d n : ℕ) [NeZero n] [NeZero (d * n)]
    (x : ZMod (d * n)) :
    (zmodProductDigits d n x).2 = zmodProductReductionRight d n x := by
  apply ZMod.val_injective n
  change (ZMod.finEquiv n
    (((ZMod.finEquiv (d * n)).symm x).modNat)).val =
      (zmodProductReductionRight d n x).val
  rw [zmod_finEquiv_val]
  change ((ZMod.finEquiv (d * n)).symm x).val % n =
    (zmodProductReductionRight d n x).val
  rw [zmod_finEquiv_symm_val]
  simp only [zmodProductReductionRight, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.val_natCast]

def zmodProductReductionRightFiberEquiv
    (d n : ℕ) [NeZero n] [NeZero (d * n)] (r : ZMod n) :
    {x : ZMod (d * n) // zmodProductReductionRight d n x = r} ≃ Fin d where
  toFun x := (zmodProductDigits d n x.1).1
  invFun i := ⟨(zmodProductDigits d n).symm (i, r), by
    have h : (zmodProductDigits d n
        ((zmodProductDigits d n).symm (i, r))).2 = r := by simp
    simpa only [zmodProductDigits_snd] using h⟩
  left_inv x := by
    apply Subtype.ext
    apply (zmodProductDigits d n).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · rfl
    · simpa only [zmodProductDigits_snd] using x.2.symm
  right_inv i := by
    change (zmodProductDigits d n
      ((zmodProductDigits d n).symm (i, r))).1 = i
    simp only [Equiv.apply_symm_apply]

theorem zmodProductReductionRight_fiber_card
    (d n : ℕ) [NeZero n] [NeZero (d * n)] (r : ZMod n) :
    (Finset.univ.filter
      (fun x : ZMod (d * n) => zmodProductReductionRight d n x = r)).card = d := by
  classical
  have h := Fintype.card_congr (zmodProductReductionRightFiberEquiv d n r)
  simpa only [Fintype.card_subtype, Fintype.card_fin] using h


theorem zmodProductReductionLeft_surjective (d n : ℕ) :
    Function.Surjective (zmodProductReductionLeft d n) :=
  ZMod.castHom_surjective _

theorem zmodProductReductionRight_surjective (d n : ℕ) :
    Function.Surjective (zmodProductReductionRight d n) :=
  ZMod.castHom_surjective _

@[simp]
lemma zmodProductReductionLeft_after_right (d n : ℕ)
    (x : ZMod (d * (d * n))) :
    zmodProductReductionLeft d n
      (zmodProductReductionRight d (d * n) x) =
        zmodProductReductionLeft d (d * n) x := by
  have h :
      (zmodProductReductionLeft d n).comp
        (zmodProductReductionRight d (d * n)) =
          zmodProductReductionLeft d (d * n) :=
    RingHom.ext_zmod _ _
  exact congrArg (fun f : ZMod (d * (d * n)) →+* ZMod d => f x) h

end Fleet661

namespace Fleet661

lemma ringProductPalette_card_mul_bound_of_linear_bounds
    {R : Type*} [CommRing R] [Fintype R]
    (A B : Finset (R × R))
    (hA : A.card ≤ Fintype.card R * (ringProductPalette A B).card)
    (hB : B.card ≤ Fintype.card R * (ringProductPalette A B).card) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  calc
    A.card * B.card ≤
        (Fintype.card R * (ringProductPalette A B).card) *
          (Fintype.card R * (ringProductPalette A B).card) :=
      Nat.mul_le_mul hA hB
    _ = (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by ring

theorem ringProductPalette_card_le_of_snd_witnesses
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (A B : Finset (R × R))
    (hwitness : ∀ a ∈ A, ∃ b ∈ B, IsUnit (a.2 - b.2)) :
    A.card ≤ Fintype.card R * (ringProductPalette A B).card := by
  have h := ringProductPalette_card_le_of_fst_witnesses
    (A.image Prod.swap) (B.image Prod.swap) (by
      intro a' ha'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hb, hu⟩ := hwitness a ha
      exact ⟨b.swap, Finset.mem_image_of_mem Prod.swap hb, hu⟩)
  simpa only [ringPoint_swap_image_card, ringProductPalette_swap] using h

theorem ringProductPalette_card_mul_bound_of_rich_fst
    {R F : Type*} [CommRing R] [Fintype R] [Field F]
    [DecidableEq R] [DecidableEq F]
    (ρ : R →+* F) (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (A B : Finset (R × R))
    (hA : 2 ≤ (A.image (fun a => ρ a.1)).card)
    (hB : 2 ≤ (B.image (fun b => ρ b.1)).card) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  have hleft := ringProductPalette_card_le_of_two_fst_residues
    ρ hunit A B hB
  have hright := ringProductPalette_card_le_of_two_fst_residues
    ρ hunit B A hA
  rw [ringProductPalette_comm B A] at hright
  exact ringProductPalette_card_mul_bound_of_linear_bounds A B hleft hright

theorem ringProductPalette_card_mul_bound_of_rich_snd
    {R F : Type*} [CommRing R] [Fintype R] [Field F]
    [DecidableEq R] [DecidableEq F]
    (ρ : R →+* F) (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (A B : Finset (R × R))
    (hA : 2 ≤ (A.image (fun a => ρ a.2)).card)
    (hB : 2 ≤ (B.image (fun b => ρ b.2)).card) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  have h := ringProductPalette_card_mul_bound_of_rich_fst
    ρ hunit (A.image Prod.swap) (B.image Prod.swap)
    (by simpa only [Finset.image_image, Function.comp_def, Prod.fst_swap] using hA)
    (by simpa only [Finset.image_image, Function.comp_def, Prod.fst_swap] using hB)
  simpa only [ringPoint_swap_image_card, ringProductPalette_swap] using h

theorem ringProductPalette_card_mul_bound_of_point_mask
    {R F : Type*} [CommRing R] [Fintype R] [Field F] [DecidableEq R]
    (ρ : R →+* F)
    (hpoint : ∀ (A B : Finset (R × R)),
      (0 : R × R) ∈ A →
      (∀ a ∈ A, ρ a.1 = 0 ∧ ρ a.2 = 0) →
      A.card * B.card ≤
        (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2)
    (A B : Finset (R × R)) (r s : F)
    (hmask : ∀ a ∈ A, ρ a.1 = r ∧ ρ a.2 = s) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨hzero, hred, hcardA, hcardB, hpalette⟩ :=
      normalize_residue_point_fiber ρ (r, s) A B a₀ ha₀ hmask
    have h := hpoint
      (A.image (fun z : R × R => z - a₀))
      (B.image (fun z : R × R => z - a₀)) hzero hred
    simpa only [hcardA, hcardB, hpalette] using h

theorem ringProductPalette_card_mul_bound_of_crossed_strips
    {R F : Type*} [CommRing R] [Fintype R] [Field F] [DecidableEq R]
    (ρ : R →+* F) (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (hpoint : ∀ (A B : Finset (R × R)),
      (0 : R × R) ∈ A →
      (∀ a ∈ A, ρ a.1 = 0 ∧ ρ a.2 = 0) →
      A.card * B.card ≤
        (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2)
    (A B : Finset (R × R)) (r s : F)
    (hAr : ∀ a ∈ A, ρ a.1 = r)
    (hBs : ∀ b ∈ B, ρ b.2 = s) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  by_cases hBoff : ∃ b ∈ B, ρ b.1 ≠ r
  · by_cases hAoff : ∃ a ∈ A, ρ a.2 ≠ s
    · obtain ⟨b₀, hb₀, hbr⟩ := hBoff
      obtain ⟨a₀, ha₀, has⟩ := hAoff
      have hleft : A.card ≤
          Fintype.card R * (ringProductPalette A B).card := by
        apply ringProductPalette_card_le_of_fst_witnesses A B
        intro a ha
        refine ⟨b₀, hb₀, hunit _ ?_⟩
        rw [map_sub, hAr a ha]
        exact sub_ne_zero.mpr (Ne.symm hbr)
      have hright : B.card ≤
          Fintype.card R * (ringProductPalette B A).card := by
        apply ringProductPalette_card_le_of_snd_witnesses B A
        intro b hb
        refine ⟨a₀, ha₀, hunit _ ?_⟩
        rw [map_sub, hBs b hb]
        exact sub_ne_zero.mpr (Ne.symm has)
      rw [ringProductPalette_comm B A] at hright
      exact ringProductPalette_card_mul_bound_of_linear_bounds A B hleft hright
    · apply ringProductPalette_card_mul_bound_of_point_mask ρ hpoint A B r s
      intro a ha
      refine ⟨hAr a ha, ?_⟩
      by_contra hne
      exact hAoff ⟨a, ha, hne⟩
  · have hBpoint : ∀ b ∈ B, ρ b.1 = r ∧ ρ b.2 = s := by
      intro b hb
      refine ⟨?_, hBs b hb⟩
      by_contra hne
      exact hBoff ⟨b, hb, hne⟩
    have h := ringProductPalette_card_mul_bound_of_point_mask
      ρ hpoint B A r s hBpoint
    simpa only [ringProductPalette_comm B A,
      Nat.mul_comm B.card A.card] using h

theorem ringProductPalette_card_mul_bound_of_zero_point_fiber
    {R F : Type*} [CommRing R] [Fintype R] [Field F]
    [DecidableEq R] [DecidableEq F]
    (ρ : R →+* F) (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (hpoint : ∀ (A B : Finset (R × R)),
      (0 : R × R) ∈ A →
      (∀ a ∈ A, ρ a.1 = 0 ∧ ρ a.2 = 0) →
      A.card * B.card ≤
        (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2)
    (A B : Finset (R × R)) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  by_cases hfst :
      2 ≤ (A.image (fun a => ρ a.1)).card ∧
        2 ≤ (B.image (fun b => ρ b.1)).card
  · exact ringProductPalette_card_mul_bound_of_rich_fst
      ρ hunit A B hfst.1 hfst.2
  by_cases hsnd :
      2 ≤ (A.image (fun a => ρ a.2)).card ∧
        2 ≤ (B.image (fun b => ρ b.2)).card
  · exact ringProductPalette_card_mul_bound_of_rich_snd
      ρ hunit A B hsnd.1 hsnd.2
  rcases product_residue_projection_classification ρ A B hfst hsnd with
    ⟨r, s, hAmask⟩ | ⟨r, s, hBmask⟩ |
      ⟨r, s, hAr, hBs⟩ | ⟨r, s, hBr, hAs⟩
  · exact ringProductPalette_card_mul_bound_of_point_mask
      ρ hpoint A B r s hAmask
  · have h := ringProductPalette_card_mul_bound_of_point_mask
      ρ hpoint B A r s hBmask
    simpa only [ringProductPalette_comm B A,
      Nat.mul_comm B.card A.card] using h
  · exact ringProductPalette_card_mul_bound_of_crossed_strips
      ρ hunit hpoint A B r s hAr hBs
  · have h := ringProductPalette_card_mul_bound_of_crossed_strips
      ρ hunit hpoint B A r s hBr hAs
    simpa only [ringProductPalette_comm B A,
      Nat.mul_comm B.card A.card] using h

end Fleet661

namespace Fleet661

noncomputable def zmodHorizontalStripReduce (d n : ℕ)
    (a : ZMod (d * n) × ZMod (d * n)) : ZMod n × ZMod n :=
  (zmodProductReductionRight d n a.1, zmodScaleDiv d n a.2)

lemma zmodHorizontalStripReduce_product (d n : ℕ)
    (a b : ZMod (d * n) × ZMod (d * n))
    (ha : zmodProductReductionLeft d n a.2 = 0)
    (hb : zmodProductReductionLeft d n b.2 = 0) :
    zmodScale d n
      (ringProductDistance (zmodHorizontalStripReduce d n a)
        (zmodHorizontalStripReduce d n b)) =
      ringProductDistance a b := by
  change zmodScale d n
    ((zmodProductReductionRight d n a.1 -
        zmodProductReductionRight d n b.1) *
      (zmodScaleDiv d n a.2 - zmodScaleDiv d n b.2)) =
        (a.1 - b.1) * (a.2 - b.2)
  rw [← map_sub (zmodProductReductionRight d n) a.1 b.1,
    zmodScale_mul_reduction_right, map_sub,
    zmodScale_scaleDiv d n a.2 ha, zmodScale_scaleDiv d n b.2 hb]

theorem zmodHorizontalStripReduce_palette_image (d n : ℕ)
    (A B : Finset (ZMod (d * n) × ZMod (d * n)))
    (hA : ∀ a ∈ A, zmodProductReductionLeft d n a.2 = 0)
    (hB : ∀ b ∈ B, zmodProductReductionLeft d n b.2 = 0) :
    (ringProductPalette
      (A.image (zmodHorizontalStripReduce d n))
      (B.image (zmodHorizontalStripReduce d n))).image (zmodScale d n) =
        ringProductPalette A B := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := Finset.mem_image.mp hz
    obtain ⟨a', ha', b', hb', hprod⟩ := mem_ringProductPalette_iff.mp ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    have hzprod : ringProductDistance a b = z := by
      calc
        ringProductDistance a b =
            zmodScale d n
              (ringProductDistance (zmodHorizontalStripReduce d n a)
                (zmodHorizontalStripReduce d n b)) :=
          (zmodHorizontalStripReduce_product d n a b (hA a ha) (hB b hb)).symm
        _ = zmodScale d n t := congrArg (zmodScale d n) hprod
        _ = z := htz
    rw [← hzprod]
    exact mem_ringProductPalette ha hb
  · intro hz
    obtain ⟨a, ha, b, hb, hval⟩ := mem_ringProductPalette_iff.mp hz
    refine Finset.mem_image.mpr
      ⟨ringProductDistance (zmodHorizontalStripReduce d n a)
        (zmodHorizontalStripReduce d n b), ?_, ?_⟩
    · exact mem_ringProductPalette
        (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    · exact (zmodHorizontalStripReduce_product d n a b
        (hA a ha) (hB b hb)).trans hval

theorem zmodHorizontalStripReduce_palette_card (d n : ℕ) [NeZero d]
    (A B : Finset (ZMod (d * n) × ZMod (d * n)))
    (hA : ∀ a ∈ A, zmodProductReductionLeft d n a.2 = 0)
    (hB : ∀ b ∈ B, zmodProductReductionLeft d n b.2 = 0) :
    (ringProductPalette
      (A.image (zmodHorizontalStripReduce d n))
      (B.image (zmodHorizontalStripReduce d n))).card =
        (ringProductPalette A B).card := by
  classical
  have himage := congrArg Finset.card
    (zmodHorizontalStripReduce_palette_image d n A B hA hB)
  have hinj := Finset.card_image_of_injective
    (ringProductPalette
      (A.image (zmodHorizontalStripReduce d n))
      (B.image (zmodHorizontalStripReduce d n)))
    (zmodScale_injective d n)
  exact hinj.symm.trans himage

/-- Recording the upper digit of the unscaled coordinate gives at most d
original points for each reduced point. The bound is exact for full strips. -/
theorem zmodHorizontalStripReduce_image_card_le
    (d n : ℕ) [NeZero n] [NeZero (d * n)]
    (A : Finset (ZMod (d * n) × ZMod (d * n)))
    (hA : ∀ a ∈ A, zmodProductReductionLeft d n a.2 = 0) :
    A.card ≤ d * (A.image (zmodHorizontalStripReduce d n)).card := by
  classical
  calc
    A.card ≤ ((Finset.univ : Finset (Fin d)) ×ˢ
        (A.image (zmodHorizontalStripReduce d n))).card := by
      apply Finset.card_le_card_of_injOn
        (fun a : ZMod (d * n) × ZMod (d * n) =>
          ((zmodProductDigits d n a.1).1, zmodHorizontalStripReduce d n a))
      · intro a ha
        exact Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
      · intro a ha a' ha' heq
        have htag := congrArg
          (Prod.fst : Fin d × (ZMod n × ZMod n) → Fin d) heq
        change (zmodProductDigits d n a.1).1 =
          (zmodProductDigits d n a'.1).1 at htag
        have hred := congrArg
          (Prod.snd : Fin d × (ZMod n × ZMod n) → ZMod n × ZMod n) heq
        change zmodHorizontalStripReduce d n a =
          zmodHorizontalStripReduce d n a' at hred
        have hx := congrArg (Prod.fst : ZMod n × ZMod n → ZMod n) hred
        change zmodProductReductionRight d n a.1 =
          zmodProductReductionRight d n a'.1 at hx
        have hy := congrArg (Prod.snd : ZMod n × ZMod n → ZMod n) hred
        change zmodScaleDiv d n a.2 = zmodScaleDiv d n a'.2 at hy
        have hfst : a.1 = a'.1 := by
          apply (zmodProductDigits d n).injective
          apply Prod.ext htag
          simpa only [zmodProductDigits_snd] using hx
        have hsnd : a.2 = a'.2 := by
          calc
            a.2 = zmodScale d n (zmodScaleDiv d n a.2) :=
              (zmodScale_scaleDiv d n a.2 (hA a ha)).symm
            _ = zmodScale d n (zmodScaleDiv d n a'.2) :=
              congrArg (zmodScale d n) hy
            _ = a'.2 := zmodScale_scaleDiv d n a'.2 (hA a' ha')
        exact Prod.ext hfst hsnd
    _ = d * (A.image (zmodHorizontalStripReduce d n)).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- A lower-modulus palette theorem transfers without loss through a common
horizontal strip. This is the sole descent input needed by the induction. -/
theorem zmodHorizontalStripReduce_transfer
    (d n : ℕ) [NeZero d] [NeZero n] [NeZero (d * n)]
    (A B : Finset (ZMod (d * n) × ZMod (d * n)))
    (hA : ∀ a ∈ A, zmodProductReductionLeft d n a.2 = 0)
    (hB : ∀ b ∈ B, zmodProductReductionLeft d n b.2 = 0)
    (hsmall :
      (A.image (zmodHorizontalStripReduce d n)).card *
        (B.image (zmodHorizontalStripReduce d n)).card ≤
      n ^ 2 * (ringProductPalette
        (A.image (zmodHorizontalStripReduce d n))
        (B.image (zmodHorizontalStripReduce d n))).card ^ 2) :
    A.card * B.card ≤ (d * n) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  have ha := zmodHorizontalStripReduce_image_card_le d n A hA
  have hb := zmodHorizontalStripReduce_image_card_le d n B hB
  have hk := zmodHorizontalStripReduce_palette_card d n A B hA hB
  calc
    A.card * B.card ≤
        (d * (A.image (zmodHorizontalStripReduce d n)).card) *
          (d * (B.image (zmodHorizontalStripReduce d n)).card) :=
      Nat.mul_le_mul ha hb
    _ = d ^ 2 *
        ((A.image (zmodHorizontalStripReduce d n)).card *
          (B.image (zmodHorizontalStripReduce d n)).card) := by ring
    _ ≤ d ^ 2 * (n ^ 2 * (ringProductPalette
        (A.image (zmodHorizontalStripReduce d n))
        (B.image (zmodHorizontalStripReduce d n))).card ^ 2) :=
      Nat.mul_le_mul_left _ hsmall
    _ = (d * n) ^ 2 * (ringProductPalette A B).card ^ 2 := by
      rw [hk]
      ring

end Fleet661

namespace Fleet661

lemma point_fiber_palette_arithmetic_unscaled
    (M a bIn bOut u m : ℕ)
    (hinside : a * bIn ≤ M ^ 2 * m ^ 2)
    (ha : a ≤ M * u)
    (houtside : bOut ≤ M * (u + 2 * m)) :
    a * (bIn + bOut) ≤ M ^ 2 * (u + m) ^ 2 := by
  have hprod : a * bOut ≤ M ^ 2 * (u ^ 2 + 2 * u * m) := by
    calc
      a * bOut ≤ (M * u) * (M * (u + 2 * m)) :=
        Nat.mul_le_mul ha houtside
      _ = M ^ 2 * (u ^ 2 + 2 * u * m) := by ring
  calc
    a * (bIn + bOut) = a * bIn + a * bOut := mul_add _ _ _
    _ ≤ M ^ 2 * m ^ 2 + M ^ 2 * (u ^ 2 + 2 * u * m) :=
      Nat.add_le_add hinside hprod
    _ = M ^ 2 * (u + m) ^ 2 := by ring

theorem opposite_axes_ringProductPalette_card_mul_bound
    {R F : Type*} [CommRing R] [Fintype R] [Field F]
    (ρ : R →+* F)
    (hunit : ∀ t : R, ρ t ≠ 0 → IsUnit t)
    (A B : Finset (R × R))
    (hA : ∀ a ∈ A, ρ a.1 = 0 ∧ ρ a.2 = 0)
    (b c : R × R) (hb : b ∈ B) (hc : c ∈ B)
    (hb₁ : ρ b.1 ≠ 0) (hb₂ : ρ b.2 = 0)
    (hc₁ : ρ c.1 = 0) (hc₂ : ρ c.2 ≠ 0) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  have hcardA := opposite_axes_ringProductPalette_card_bound
    ρ hunit A B hA b c hb hc hb₁ hb₂ hc₁ hc₂
  have hcardB : B.card ≤ (Fintype.card R) ^ 2 := by
    have h := Finset.card_le_card
      (show B ⊆ (Finset.univ : Finset (R × R)) from Finset.subset_univ _)
    simpa only [Finset.card_univ, Fintype.card_prod, pow_two] using h
  calc
    A.card * B.card ≤
        (ringProductPalette A B).card ^ 2 * (Fintype.card R) ^ 2 :=
      Nat.mul_le_mul hcardA hcardB
    _ = (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := mul_comm _ _

theorem ringProductPalette_zero_point_fiber_bound_of_common_strips
    {R F : Type*} [CommRing R] [Fintype R] [Field F]
    (ρ : R →+* F)
    (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (hstrip : ∀ (X Y : Finset (R × R)),
      ((∀ x ∈ X, ρ x.1 = 0) ∧ (∀ y ∈ Y, ρ y.1 = 0)) ∨
        ((∀ x ∈ X, ρ x.2 = 0) ∧ (∀ y ∈ Y, ρ y.2 = 0)) →
      X.card * Y.card ≤
        (Fintype.card R) ^ 2 * (ringProductPalette X Y).card ^ 2)
    (A B : Finset (R × R))
    (hzero : (0 : R × R) ∈ A)
    (hA : ∀ a ∈ A, ρ a.1 = 0 ∧ ρ a.2 = 0) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  let : Fintype Rˣ :=
    Fintype.ofInjective (fun u : Rˣ => (u : R))
      (fun _ _ h => Units.ext h)
  let D := ringProductPalette A B
  let U := D.filter (IsUnit : R → Prop)
  let N := D.filter (fun d => ¬ IsUnit d)
  have hpartition : U.card + N.card = D.card := by
    dsimp only [U, N]
    exact Finset.card_filter_add_card_filter_not (s := D) (IsUnit : R → Prop)
  have hproduct_mem (b : R × R) (hb : b ∈ B) : b.1 * b.2 ∈ D := by
    have h := mem_ringProductPalette hzero hb
    change (0 - b.1) * (0 - b.2) ∈ D at h
    simpa only [zero_sub, neg_mul_neg] using h
  by_cases hU : U.Nonempty
  · obtain ⟨d, hd⟩ := hU
    obtain ⟨hdD, hdu⟩ := Finset.mem_filter.mp hd
    obtain ⟨a₀, ha₀, b₀, hb₀, hval⟩ := mem_ringProductPalette_iff.mp hdD
    have hprod : ρ b₀.1 * ρ b₀.2 ≠ 0 := by
      have hn := (IsUnit.map ρ hdu).ne_zero
      rw [← hval] at hn
      simpa only [ringProductDistance, map_mul, map_sub,
        (hA a₀ ha₀).1, (hA a₀ ha₀).2, zero_sub, neg_mul_neg] using hn
    have hb₁ : ρ b₀.1 ≠ 0 := left_ne_zero_of_mul hprod
    have hb₂ : ρ b₀.2 ≠ 0 := right_ne_zero_of_mul hprod
    have hcardA : A.card ≤ Fintype.card R * U.card := by
      have h := ring_product_card_le_fst_set_mul_of_pins
        A (Finset.univ : Finset R) U (fun _ => b₀)
        (fun _ _ => Finset.mem_univ _)
        (by
          intro a ha
          apply hunit
          rw [map_sub, (hA a ha).1, zero_sub]
          exact neg_ne_zero.mpr hb₁)
        (by
          intro a ha
          apply Finset.mem_filter.mpr
          refine ⟨mem_ringProductPalette ha hb₀, hunit _ ?_⟩
          simpa only [ringProductDistance, map_mul, map_sub,
            (hA a ha).1, (hA a ha).2, zero_sub, neg_mul_neg] using
            mul_ne_zero hb₁ hb₂)
      simpa only [Finset.card_univ] using h
    let BIn := B.filter (fun b => ρ b.1 = 0 ∧ ρ b.2 = 0)
    let BOut := B.filter (fun b => ¬ (ρ b.1 = 0 ∧ ρ b.2 = 0))
    have hBcard : B.card = BIn.card + BOut.card := by
      dsimp only [BIn, BOut]
      exact (Finset.card_filter_add_card_filter_not (s := B)
        (fun b : R × R => ρ b.1 = 0 ∧ ρ b.2 = 0)).symm
    have hBIn : ∀ b ∈ BIn, ρ b.1 = 0 ∧ ρ b.2 = 0 := by
      intro b hb
      exact (Finset.mem_filter.mp hb).2
    have hBOutUnits : ∀ b ∈ BOut, IsUnit b.1 ∨ IsUnit b.2 := by
      intro b hb
      have hnot := (Finset.mem_filter.mp hb).2
      by_cases h₁ : ρ b.1 = 0
      · right
        apply hunit
        intro h₂
        exact hnot ⟨h₁, h₂⟩
      · exact Or.inl (hunit _ h₁)
    have hunitCard : Fintype.card Rˣ ≤ Fintype.card R :=
      Fintype.card_le_of_injective (fun u : Rˣ => (u : R))
        (fun _ _ h => Units.ext h)
    have hcardOut : BOut.card ≤ Fintype.card R * (U.card + 2 * N.card) := by
      calc
        BOut.card ≤ Fintype.card Rˣ * (U.card + 2 * N.card) :=
          unit_coordinate_product_palette_card_bound BOut D hBOutUnits
            (fun b hb => hproduct_mem b (Finset.mem_filter.mp hb).1)
        _ ≤ Fintype.card R * (U.card + 2 * N.card) :=
          Nat.mul_le_mul_right _ hunitCard
    have hinsideSubset : ringProductPalette A BIn ⊆ N := by
      intro d hd
      obtain ⟨a, ha, b, hb, hval⟩ := mem_ringProductPalette_iff.mp hd
      apply Finset.mem_filter.mpr
      constructor
      · have hm : ringProductDistance a b ∈ D :=
          mem_ringProductPalette ha (Finset.mem_filter.mp hb).1
        exact hval ▸ hm
      · intro hu
        have hn := (IsUnit.map ρ hu).ne_zero
        apply hn
        rw [← hval]
        simp only [ringProductDistance, map_mul, map_sub,
          (hA a ha).1, (hBIn b hb).1, sub_self, zero_mul]
    have hinsideCard : (ringProductPalette A BIn).card ≤ N.card :=
      Finset.card_le_card hinsideSubset
    have hinsideSq :
        (ringProductPalette A BIn).card ^ 2 ≤ N.card ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hinsideCard hinsideCard
    have hinsideRaw := hstrip A BIn
      (Or.inl ⟨fun a ha => (hA a ha).1, fun b hb => (hBIn b hb).1⟩)
    have hinside : A.card * BIn.card ≤ (Fintype.card R) ^ 2 * N.card ^ 2 :=
      hinsideRaw.trans (Nat.mul_le_mul_left ((Fintype.card R) ^ 2) hinsideSq)
    have htotal := point_fiber_palette_arithmetic_unscaled
      (Fintype.card R) A.card BIn.card BOut.card U.card N.card
      hinside hcardA hcardOut
    rw [← hBcard, hpartition] at htotal
    exact htotal
  · have haxes : ∀ b ∈ B, ρ b.1 = 0 ∨ ρ b.2 = 0 := by
      intro b hb
      by_cases h₁ : ρ b.1 = 0
      · exact Or.inl h₁
      · right
        by_contra h₂
        apply hU
        refine ⟨b.1 * b.2, Finset.mem_filter.mpr ⟨hproduct_mem b hb, ?_⟩⟩
        apply hunit
        rw [map_mul]
        exact mul_ne_zero h₁ h₂
    by_cases hfirst : ∃ b ∈ B, ρ b.1 ≠ 0
    · obtain ⟨b, hb, hb₁⟩ := hfirst
      have hb₂ : ρ b.2 = 0 := (haxes b hb).resolve_left hb₁
      by_cases hsecond : ∃ c ∈ B, ρ c.2 ≠ 0
      · obtain ⟨c, hc, hc₂⟩ := hsecond
        have hc₁ : ρ c.1 = 0 := (haxes c hc).resolve_right hc₂
        exact opposite_axes_ringProductPalette_card_mul_bound
          ρ hunit A B hA b c hb hc hb₁ hb₂ hc₁ hc₂
      · apply hstrip A B
        right
        refine ⟨fun a ha => (hA a ha).2, ?_⟩
        intro c hc
        by_contra hne
        exact hsecond ⟨c, hc, hne⟩
    · apply hstrip A B
      left
      refine ⟨fun a ha => (hA a ha).1, ?_⟩
      intro b hb
      by_contra hne
      exact hfirst ⟨b, hb, hne⟩

theorem ringProductPalette_card_mul_bound_of_common_zero_strips
    {R F : Type*} [CommRing R] [Fintype R] [Field F]
    [DecidableEq R] [DecidableEq F]
    (ρ : R →+* F)
    (hunit : ∀ z : R, ρ z ≠ 0 → IsUnit z)
    (hstrip : ∀ (X Y : Finset (R × R)),
      ((∀ x ∈ X, ρ x.1 = 0) ∧ (∀ y ∈ Y, ρ y.1 = 0)) ∨
        ((∀ x ∈ X, ρ x.2 = 0) ∧ (∀ y ∈ Y, ρ y.2 = 0)) →
      X.card * Y.card ≤
        (Fintype.card R) ^ 2 * (ringProductPalette X Y).card ^ 2)
    (A B : Finset (R × R)) :
    A.card * B.card ≤
      (Fintype.card R) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  exact ringProductPalette_card_mul_bound_of_zero_point_fiber ρ hunit
    (fun X Y hzero hX =>
      ringProductPalette_zero_point_fiber_bound_of_common_strips
        ρ hunit hstrip X Y hzero hX) A B

end Fleet661

namespace Fleet661

theorem ringProductPalette_zmod_one_card_mul_bound
    (A B : Finset (ZMod 1 × ZMod 1)) :
    A.card * B.card ≤ (ringProductPalette A B).card ^ 2 := by
  classical
  by_cases hA : A = ∅
  · simp [hA]
  by_cases hB : B = ∅
  · simp [hB]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hB
  have hk : 0 < (ringProductPalette A B).card :=
    Finset.card_pos.mpr ⟨ringProductDistance a b, mem_ringProductPalette ha hb⟩
  have hcardA : A.card ≤ 1 := by
    have h := Finset.card_le_card
      (show A ⊆ (Finset.univ : Finset (ZMod 1 × ZMod 1))
        from Finset.subset_univ _)
    simpa only [Finset.card_univ, Fintype.card_prod, ZMod.card, one_mul] using h
  have hcardB : B.card ≤ 1 := by
    have h := Finset.card_le_card
      (show B ⊆ (Finset.univ : Finset (ZMod 1 × ZMod 1))
        from Finset.subset_univ _)
    simpa only [Finset.card_univ, Fintype.card_prod, ZMod.card, one_mul] using h
  have hab : A.card * B.card ≤ 1 := by
    simpa only [one_mul] using Nat.mul_le_mul hcardA hcardB
  have hk' : 1 ≤ (ringProductPalette A B).card ^ 2 := by nlinarith
  exact hab.trans hk'

/-- Identifies the pre-existing successor reduction with the product-modulus
reduction. The two ring homomorphisms have the same cyclic source. -/
lemma primePowerReduction_succ_product (p e : ℕ) :
    (primePowerReduction p (e + 1) (Nat.succ_ne_zero e)).comp
      (ZMod.ringEquivCongr (pow_succ' p e).symm).toRingHom =
        zmodProductReductionLeft p (p ^ e) :=
  RingHom.ext_zmod _ _

lemma zmodProductReductionLeft_primePower_isUnit
    {p : ℕ} (hp : p.Prime) (e : ℕ)
    (t : ZMod (p * p ^ e))
    (ht : zmodProductReductionLeft p (p ^ e) t ≠ 0) :
    IsUnit t := by
  let E : ZMod (p * p ^ e) ≃+* ZMod (p ^ (e + 1)) :=
    ZMod.ringEquivCongr (pow_succ' p e).symm
  have hred := DFunLike.congr_fun (primePowerReduction_succ_product p e) t
  change primePowerReduction p (e + 1) (Nat.succ_ne_zero e) (E t) =
    zmodProductReductionLeft p (p ^ e) t at hred
  have hu : IsUnit (E t) :=
    primePowerReduction_isUnit hp (Nat.succ_ne_zero e) (E t)
      (by rw [hred]; exact ht)
  simpa only [RingEquiv.symm_apply_apply] using hu.map E.symm

/-- The universal product-palette inequality at every prime-power modulus.
This is a finite-ring theorem; it is not the real Euclidean Erdos661 target. -/
theorem prime_power_ringProductPalette_card_mul_bound
    (p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, ∀ A B : Finset (ZMod (p ^ e) × ZMod (p ^ e)),
      A.card * B.card ≤ (p ^ e) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  intro e
  induction e with
  | zero =>
      rw [pow_zero]
      intro A B
      simpa only [one_pow, one_mul] using
        ringProductPalette_zmod_one_card_mul_bound A B
  | succ e ih =>
      rw [pow_succ' p e]
      intro A B
      let : NeZero p := ⟨hp.ne_zero⟩
      let : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      let : NeZero (p * p ^ e) :=
        ⟨mul_ne_zero hp.ne_zero (pow_ne_zero e hp.ne_zero)⟩
      have hstrip :
          ∀ X Y : Finset (ZMod (p * p ^ e) × ZMod (p * p ^ e)),
          ((∀ x ∈ X, zmodProductReductionLeft p (p ^ e) x.1 = 0) ∧
            (∀ y ∈ Y, zmodProductReductionLeft p (p ^ e) y.1 = 0)) ∨
          ((∀ x ∈ X, zmodProductReductionLeft p (p ^ e) x.2 = 0) ∧
            (∀ y ∈ Y, zmodProductReductionLeft p (p ^ e) y.2 = 0)) →
          X.card * Y.card ≤
            (Fintype.card (ZMod (p * p ^ e))) ^ 2 *
              (ringProductPalette X Y).card ^ 2 := by
        intro X Y hXY
        rcases hXY with ⟨hX, hY⟩ | ⟨hX, hY⟩
        · have hXs : ∀ x ∈ X.image Prod.swap,
              zmodProductReductionLeft p (p ^ e) x.2 = 0 := by
            intro x hx
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            simpa only [Prod.snd_swap] using hX a ha
          have hYs : ∀ y ∈ Y.image Prod.swap,
              zmodProductReductionLeft p (p ^ e) y.2 = 0 := by
            intro y hy
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
            simpa only [Prod.snd_swap] using hY b hb
          have h := zmodHorizontalStripReduce_transfer p (p ^ e)
            (X.image Prod.swap) (Y.image Prod.swap) hXs hYs
            (ih
              ((X.image Prod.swap).image (zmodHorizontalStripReduce p (p ^ e)))
              ((Y.image Prod.swap).image (zmodHorizontalStripReduce p (p ^ e))))
          simpa only [ringPoint_swap_image_card, ringProductPalette_swap,
            ZMod.card] using h
        · have h := zmodHorizontalStripReduce_transfer p (p ^ e)
            X Y hX hY
            (ih (X.image (zmodHorizontalStripReduce p (p ^ e)))
              (Y.image (zmodHorizontalStripReduce p (p ^ e))))
          simpa only [ZMod.card] using h
      have h :=
        ringProductPalette_card_mul_bound_of_common_zero_strips
          (zmodProductReductionLeft p (p ^ e))
          (zmodProductReductionLeft_primePower_isUnit hp e)
          hstrip A B
      simpa only [ZMod.card] using h

end Fleet661

namespace Fleet661

/-- The strictly positive support of a real weight on a finite type. -/
noncomputable def positiveWeightSupport {X : Type*} [Fintype X]
    (w : X → ℝ) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => 0 < w x)

@[simp]
lemma mem_positiveWeightSupport_iff {X : Type*} [Fintype X]
    {w : X → ℝ} {x : X} :
    x ∈ positiveWeightSupport w ↔ 0 < w x := by
  classical
  simp [positiveWeightSupport]

/-- Subtract the same amount at every point of the original positive support. -/
noncomputable def peelWeight {X : Type*}
    (w : X → ℝ) (s : ℝ) (x : X) : ℝ := by
  classical
  exact if 0 < w x then w x - s else 0

lemma peelWeight_of_pos {X : Type*}
    (w : X → ℝ) (s : ℝ) (x : X) (hx : 0 < w x) :
    peelWeight w s x = w x - s := by
  simp [peelWeight, hx]

lemma peelWeight_of_nonpos {X : Type*}
    (w : X → ℝ) (s : ℝ) (x : X) (hx : w x ≤ 0) :
    peelWeight w s x = 0 := by
  simp [peelWeight, not_lt.mpr hx]

lemma peelWeight_nonneg {X : Type*}
    (w : X → ℝ) (s : ℝ)
    (hstep : ∀ x, 0 < w x → s ≤ w x) :
    ∀ x, 0 ≤ peelWeight w s x := by
  intro x
  by_cases hx : 0 < w x
  · rw [peelWeight_of_pos w s x hx]
    exact sub_nonneg.mpr (hstep x hx)
  · simp [peelWeight, hx]

lemma sum_peelWeight {X : Type*} [Fintype X]
    (w : X → ℝ) (s : ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, peelWeight w s x) =
      (∑ x, w x) - ((positiveWeightSupport w).card : ℝ) * s := by
  classical
  have hpoint (x : X) :
      peelWeight w s x = w x - (if 0 < w x then s else 0) := by
    by_cases hx : 0 < w x
    · simp [peelWeight, hx]
    · have hz : w x = 0 := le_antisymm (not_lt.mp hx) (hw x)
      simp [peelWeight, hz]
  have hcost :
      (∑ x, if 0 < w x then s else 0) =
        ((positiveWeightSupport w).card : ℝ) * s := by
    rw [← Finset.sum_filter]
    simp [positiveWeightSupport, nsmul_eq_mul]
  calc
    (∑ x, peelWeight w s x) =
        ∑ x, (w x - (if 0 < w x then s else 0)) :=
      Finset.sum_congr rfl (fun x _ => hpoint x)
    _ = (∑ x, w x) - ((positiveWeightSupport w).card : ℝ) * s := by
      rw [Finset.sum_sub_distrib, hcost]

lemma positiveWeightSupport_peelWeight_subset {X : Type*} [Fintype X]
    (w : X → ℝ) (s : ℝ) :
    positiveWeightSupport (peelWeight w s) ⊆ positiveWeightSupport w := by
  intro x hx
  rw [mem_positiveWeightSupport_iff] at hx ⊢
  by_contra hnot
  simp [peelWeight, hnot] at hx

lemma positiveWeightSupport_peelWeight_card_lt {X : Type*} [Fintype X]
    (w : X → ℝ) (s : ℝ) (x0 : X)
    (hx : 0 < w x0) (heq : w x0 = s) :
    (positiveWeightSupport (peelWeight w s)).card <
      (positiveWeightSupport w).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset
    (positiveWeightSupport_peelWeight_subset w s)).2
  refine ⟨x0, mem_positiveWeightSupport_iff.mpr hx, ?_⟩
  simp [peelWeight, heq]

/-- Two-term Cauchy--Schwarz in the form needed to remove equal support layers. -/
lemma sqrt_peel_add_le {a b s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hsa : s ≤ a) (hrb : r ≤ b) :
    Real.sqrt ((a - s) * (b - r)) + Real.sqrt (s * r) ≤
      Real.sqrt (a * b) := by
  have hsq :
      (Real.sqrt (a - s) * Real.sqrt (b - r) +
        Real.sqrt s * Real.sqrt r) ^ 2 ≤ a * b := by
    calc
      _ ≤ ((Real.sqrt (a - s)) ^ 2 + (Real.sqrt s) ^ 2) *
          ((Real.sqrt (b - r)) ^ 2 + (Real.sqrt r) ^ 2) := by
        nlinarith [sq_nonneg
          (Real.sqrt (a - s) * Real.sqrt r -
            Real.sqrt s * Real.sqrt (b - r))]
      _ = a * b := by
        rw [Real.sq_sqrt (sub_nonneg.mpr hsa), Real.sq_sqrt hs,
          Real.sq_sqrt (sub_nonneg.mpr hrb), Real.sq_sqrt hr]
        ring
  simpa only [Real.sqrt_mul (sub_nonneg.mpr hsa) (b - r),
    Real.sqrt_mul hs r] using (Real.le_sqrt_of_sq_le hsq)

end Fleet661

namespace Fleet661

lemma exists_positive_weight_minimum {X : Type*} [Fintype X]
    (w : X → ℝ) (hpos : 0 < ∑ x, w x) :
    ∃ x₀, 0 < w x₀ ∧ ∀ x, 0 < w x → w x₀ ≤ w x := by
  classical
  let S : Finset X := Finset.univ.filter (fun x => 0 < w x)
  have hS : S.Nonempty := by
    by_contra hS
    have hw : ∀ x, w x ≤ 0 := by
      intro x
      by_contra hx
      exact hS ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, lt_of_not_ge hx⟩⟩
    have hsum : (∑ x, w x) ≤ 0 :=
      Finset.sum_nonpos (fun x _ => hw x)
    exact (not_le_of_gt hpos) hsum
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image S w hS
  refine ⟨x₀, (Finset.mem_filter.mp hx₀).2, ?_⟩
  intro x hx
  exact hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

lemma exists_equal_mass_peel {n m a b : ℝ}
    (hn : 0 < n) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    ∃ d s r : ℝ,
      0 < d ∧ 0 < s ∧ 0 < r ∧
      n * s = d ∧ m * r = d ∧
      s ≤ a ∧ r ≤ b ∧ (s = a ∨ r = b) := by
  rcases le_total (n * a) (m * b) with h | h
  · refine ⟨n * a, a, (n * a) / m,
      mul_pos hn ha, ha, div_pos (mul_pos hn ha) hm,
      rfl, ?_, le_rfl, ?_, Or.inl rfl⟩
    · field_simp [ne_of_gt hm]
    · exact (div_le_iff₀ hm).2 (by simpa only [mul_comm] using h)
  · refine ⟨m * b, (m * b) / n, b,
      mul_pos hm hb, div_pos (mul_pos hm hb) hn, hb,
      ?_, rfl, ?_, le_rfl, Or.inr rfl⟩
    · field_simp [ne_of_gt hn]
    · exact (div_le_iff₀ hn).2 (by simpa only [mul_comm] using h)

end Fleet661

namespace Fleet661

lemma equal_mass_peel_palette_cost {n m M k d s r : ℝ}
    (hM : 0 ≤ M) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hns : n * s = d) (hmr : m * r = d)
    (hcard : n * m ≤ M ^ 2 * k ^ 2) :
    d ≤ M * k * Real.sqrt (s * r) := by
  have hsr : 0 ≤ s * r := mul_nonneg hs hr
  have hleft : d ^ 2 = n * m * (s * r) := by
    calc
      d ^ 2 = (n * s) * (m * r) := by rw [hns, hmr]; ring
      _ = n * m * (s * r) := by ring
  have hright :
      (M * k * Real.sqrt (s * r)) ^ 2 = M ^ 2 * k ^ 2 * (s * r) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hsr]
  have hsq : d ^ 2 ≤ (M * k * Real.sqrt (s * r)) ^ 2 := by
    rw [hleft, hright]
    exact mul_le_mul_of_nonneg_right hcard hsr
  have hnonneg : 0 ≤ M * k * Real.sqrt (s * r) :=
    mul_nonneg (mul_nonneg hM hk) (Real.sqrt_nonneg _)
  exact (sq_le_sq₀ hd hnonneg).mp hsq

end Fleet661

namespace Fleet661

theorem finite_weighted_cap_bound_of_card_bound_equal_mass
    {X Y C : Type*} [Fintype X] [Fintype Y] [Fintype C]
    (Φ : X → Y → C) (M : ℝ) (hM : 0 ≤ M)
    (hsets : ∀ (A : Finset X) (B : Finset Y) (D : Finset C),
      (∀ x ∈ A, ∀ y ∈ B, Φ x y ∈ D) →
      (A.card : ℝ) * (B.card : ℝ) ≤ M ^ 2 * (D.card : ℝ) ^ 2)
    (w : X → ℝ) (v : Y → ℝ) (h : C → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hh : ∀ c, 0 ≤ h c)
    (hmass : (∑ x, w x) = ∑ y, v y)
    (hcap : ∀ x y, Real.sqrt (w x * v y) ≤ h (Φ x y)) :
    (∑ x, w x) ≤ M * ∑ c, h c := by
  classical
  have H : ∀ N : ℕ, ∀ (w : X → ℝ) (v : Y → ℝ) (h : C → ℝ),
      (positiveWeightSupport w).card + (positiveWeightSupport v).card = N →
      (∀ x, 0 ≤ w x) → (∀ y, 0 ≤ v y) → (∀ c, 0 ≤ h c) →
      (∑ x, w x) = (∑ y, v y) →
      (∀ x y, Real.sqrt (w x * v y) ≤ h (Φ x y)) →
      (∑ x, w x) ≤ M * ∑ c, h c := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
        intro w v h hN hw hv hh hmass hcap
        by_cases hpos : 0 < ∑ x, w x
        · have hposv : 0 < ∑ y, v y := by rwa [← hmass]
          obtain ⟨x₀, hx₀, hminw⟩ := exists_positive_weight_minimum w hpos
          obtain ⟨y₀, hy₀, hminv⟩ := exists_positive_weight_minimum v hposv
          have hn : 0 < ((positiveWeightSupport w).card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr
              ⟨x₀, mem_positiveWeightSupport_iff.mpr hx₀⟩)
          have hm : 0 < ((positiveWeightSupport v).card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr
              ⟨y₀, mem_positiveWeightSupport_iff.mpr hy₀⟩)
          obtain ⟨d, s, r, hd, hs, hr, hns, hmr, hsa, hrb, hend⟩ :=
            exists_equal_mass_peel hn hm hx₀ hy₀
          have hsw : ∀ x, 0 < w x → s ≤ w x :=
            fun x hx => hsa.trans (hminw x hx)
          have hrv : ∀ y, 0 < v y → r ≤ v y :=
            fun y hy => hrb.trans (hminv y hy)
          let w' : X → ℝ := peelWeight w s
          let v' : Y → ℝ := peelWeight v r
          let δ : ℝ := Real.sqrt (s * r)
          let P : Finset C :=
            ((positiveWeightSupport w) ×ˢ (positiveWeightSupport v)).image
              (fun xy => Φ xy.1 xy.2)
          let h' : C → ℝ := fun c => h c - if c ∈ P then δ else 0
          have hmemP : ∀ x, 0 < w x → ∀ y, 0 < v y → Φ x y ∈ P := by
            intro x hx y hy
            exact Finset.mem_image.mpr ⟨(x, y),
              Finset.mem_product.mpr
                ⟨mem_positiveWeightSupport_iff.mpr hx,
                  mem_positiveWeightSupport_iff.mpr hy⟩, rfl⟩
          have hδh : ∀ c ∈ P, δ ≤ h c := by
            intro c hc
            obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hc
            have hx : 0 < w x :=
              mem_positiveWeightSupport_iff.mp (Finset.mem_product.mp hxy).1
            have hy : 0 < v y :=
              mem_positiveWeightSupport_iff.mp (Finset.mem_product.mp hxy).2
            exact (Real.sqrt_le_sqrt
              (mul_le_mul (hsw x hx) (hrv y hy) hr.le (hw x))).trans
                (hcap x y)
          have hw' : ∀ x, 0 ≤ w' x :=
            peelWeight_nonneg w s hsw
          have hv' : ∀ y, 0 ≤ v' y :=
            peelWeight_nonneg v r hrv
          have hh' : ∀ c, 0 ≤ h' c := by
            intro c
            by_cases hc : c ∈ P
            · simpa only [h', if_pos hc] using sub_nonneg.mpr (hδh c hc)
            · simpa only [h', if_neg hc, sub_zero] using hh c
          have hcap' : ∀ x y, Real.sqrt (w' x * v' y) ≤ h' (Φ x y) := by
            intro x y
            by_cases hx : 0 < w x
            · by_cases hy : 0 < v y
              · have hrev := sqrt_peel_add_le
                  hs.le hr.le (hsw x hx) (hrv y hy)
                have hpin := hcap x y
                have hPc := hmemP x hx y hy
                change Real.sqrt
                    (peelWeight w s x * peelWeight v r y) ≤
                  h (Φ x y) - if Φ x y ∈ P then δ else 0
                simp only [peelWeight, if_pos hx, if_pos hy, if_pos hPc]
                dsimp only [δ]
                linarith
              · have hz : v' y = 0 := by simp only [v', peelWeight, if_neg hy]
                rw [hz, mul_zero, Real.sqrt_zero]
                exact hh' (Φ x y)
            · have hz : w' x = 0 := by simp only [w', peelWeight, if_neg hx]
              rw [hz, zero_mul, Real.sqrt_zero]
              exact hh' (Φ x y)
          have hsumw : (∑ x, w' x) = (∑ x, w x) - d := by
            rw [show (∑ x, w' x) =
              (∑ x, w x) - ((positiveWeightSupport w).card : ℝ) * s from
                sum_peelWeight w s hw, hns]
          have hsumv : (∑ y, v' y) = (∑ y, v y) - d := by
            rw [show (∑ y, v' y) =
              (∑ y, v y) - ((positiveWeightSupport v).card : ℝ) * r from
                sum_peelWeight v r hv, hmr]
          have hmass' : (∑ x, w' x) = ∑ y, v' y := by
            rw [hsumw, hsumv, hmass]
          have hsumh : (∑ c, h' c) = (∑ c, h c) - (P.card : ℝ) * δ := by
            simp [h', Finset.sum_sub_distrib, nsmul_eq_mul]
          have hcw : (positiveWeightSupport w').card ≤
              (positiveWeightSupport w).card :=
            Finset.card_le_card (positiveWeightSupport_peelWeight_subset w s)
          have hcv : (positiveWeightSupport v').card ≤
              (positiveWeightSupport v).card :=
            Finset.card_le_card (positiveWeightSupport_peelWeight_subset v r)
          have hlt : (positiveWeightSupport w').card +
              (positiveWeightSupport v').card < N := by
            rw [← hN]
            rcases hend with hsmin | hrmin
            · have hltw : (positiveWeightSupport w').card <
                  (positiveWeightSupport w).card :=
                positiveWeightSupport_peelWeight_card_lt w s x₀ hx₀ hsmin.symm
              omega
            · have hltv : (positiveWeightSupport v').card <
                  (positiveWeightSupport v).card :=
                positiveWeightSupport_peelWeight_card_lt v r y₀ hy₀ hrmin.symm
              omega
          have hPcard :
              ((positiveWeightSupport w).card : ℝ) *
                  ((positiveWeightSupport v).card : ℝ) ≤
                M ^ 2 * (P.card : ℝ) ^ 2 :=
            hsets (positiveWeightSupport w) (positiveWeightSupport v) P
              (fun x hx y hy => hmemP x
                (mem_positiveWeightSupport_iff.mp hx) y
                (mem_positiveWeightSupport_iff.mp hy))
          have hcost : d ≤ M * (P.card : ℝ) * δ :=
            equal_mass_peel_palette_cost hM (Nat.cast_nonneg _) hd.le hs.le hr.le
              hns hmr hPcard
          have hres := ih
            ((positiveWeightSupport w').card + (positiveWeightSupport v').card)
            hlt w' v' h' rfl hw' hv' hh' hmass' hcap'
          rw [hsumw, hsumh] at hres
          calc
            (∑ x, w x) = ((∑ x, w x) - d) + d := by ring
            _ ≤ M * ((∑ c, h c) - (P.card : ℝ) * δ) +
                M * (P.card : ℝ) * δ := add_le_add hres hcost
            _ = M * ∑ c, h c := by ring
        · exact (le_of_not_gt hpos).trans
            (mul_nonneg hM (Finset.sum_nonneg (fun c _ => hh c)))
  exact H
    ((positiveWeightSupport w).card + (positiveWeightSupport v).card)
    w v h rfl hw hv hh hmass hcap

end Fleet661

namespace Fleet661

theorem finite_weighted_cap_bound_of_card_bound
    {X Y C : Type*} [Fintype X] [Fintype Y] [Fintype C]
    (Φ : X → Y → C) (M : ℝ) (hM : 0 ≤ M)
    (hsets : ∀ (A : Finset X) (B : Finset Y) (D : Finset C),
      (∀ x ∈ A, ∀ y ∈ B, Φ x y ∈ D) →
      (A.card : ℝ) * (B.card : ℝ) ≤ M ^ 2 * (D.card : ℝ) ^ 2)
    (w : X → ℝ) (v : Y → ℝ) (h : C → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hh : ∀ c, 0 ≤ h c)
    (hcap : ∀ x y, Real.sqrt (w x * v y) ≤ h (Φ x y)) :
    (∑ x, w x) * (∑ y, v y) ≤ M ^ 2 * (∑ c, h c) ^ 2 := by
  classical
  let W : ℝ := ∑ x, w x
  let V : ℝ := ∑ y, v y
  let T : ℝ := Real.sqrt (W * V)
  have hW : 0 ≤ W := Finset.sum_nonneg (fun x _ => hw x)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun y _ => hv y)
  have hH : 0 ≤ ∑ c, h c := Finset.sum_nonneg (fun c _ => hh c)
  have hWV : 0 ≤ W * V := mul_nonneg hW hV
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hTsq : T * T = W * V := by
    simpa only [pow_two] using Real.sq_sqrt hWV
  change W * V ≤ M ^ 2 * (∑ c, h c) ^ 2
  by_cases hzero : W * V = 0
  · rw [hzero]
    exact mul_nonneg (sq_nonneg M) (sq_nonneg _)
  have hprodpos : 0 < W * V := by
    rcases eq_or_lt_of_le hWV with hz | hz
    · exact False.elim (hzero hz.symm)
    · exact hz
  have hTpos : 0 < T := Real.sqrt_pos.mpr hprodpos
  have hscaledmass :
      (∑ x, V * w x) = ∑ y, W * v y := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change V * W = W * V
    ring
  have hscaledcap : ∀ x y,
      Real.sqrt ((V * w x) * (W * v y)) ≤ T * h (Φ x y) := by
    intro x y
    calc
      Real.sqrt ((V * w x) * (W * v y)) =
          Real.sqrt ((W * V) * (w x * v y)) := by
            congr 1
            ring
      _ = T * Real.sqrt (w x * v y) := Real.sqrt_mul hWV _
      _ ≤ T * h (Φ x y) := mul_le_mul_of_nonneg_left (hcap x y) hT
  have hscaled := finite_weighted_cap_bound_of_card_bound_equal_mass
    Φ M hM hsets (fun x => V * w x) (fun y => W * v y)
    (fun c => T * h c)
    (fun x => mul_nonneg hV (hw x))
    (fun y => mul_nonneg hW (hv y))
    (fun c => mul_nonneg hT (hh c))
    hscaledmass hscaledcap
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hscaled
  change V * W ≤ M * (T * ∑ c, h c) at hscaled
  have hscaled' : T * T ≤ T * (M * ∑ c, h c) := by
    calc
      T * T = W * V := hTsq
      _ = V * W := mul_comm _ _
      _ ≤ M * (T * ∑ c, h c) := hscaled
      _ = T * (M * ∑ c, h c) := by ring
  have hbound : T ≤ M * ∑ c, h c := by
    by_contra hnot
    have hlt : M * (∑ c, h c) < T := lt_of_not_ge hnot
    exact (not_lt_of_ge hscaled') (mul_lt_mul_of_pos_left hlt hTpos)
  calc
    W * V = T * T := hTsq.symm
    _ ≤ (M * ∑ c, h c) * (M * ∑ c, h c) :=
      mul_le_mul hbound hbound hT (mul_nonneg hM hH)
    _ = M ^ 2 * (∑ c, h c) ^ 2 := by ring

theorem finite_l2_cap_bound_of_card_bound
    {X Y C : Type*} [Fintype X] [Fintype Y] [Fintype C]
    (Φ : X → Y → C) (M : ℝ) (hM : 0 ≤ M)
    (hsets : ∀ (A : Finset X) (B : Finset Y) (D : Finset C),
      (∀ x ∈ A, ∀ y ∈ B, Φ x y ∈ D) →
      (A.card : ℝ) * (B.card : ℝ) ≤ M ^ 2 * (D.card : ℝ) ^ 2)
    (f : X → ℝ) (g : Y → ℝ) (h : C → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hh : ∀ c, 0 ≤ h c)
    (hcap : ∀ x y, f x * g y ≤ h (Φ x y)) :
    (∑ x, (f x) ^ 2) * (∑ y, (g y) ^ 2) ≤
      M ^ 2 * (∑ c, h c) ^ 2 := by
  apply finite_weighted_cap_bound_of_card_bound Φ M hM hsets
    (fun x => (f x) ^ 2) (fun y => (g y) ^ 2) h
    (fun x => sq_nonneg _) (fun y => sq_nonneg _) hh
  intro x y
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (hf x) (hg y))]
  exact hcap x y

end Fleet661

namespace Fleet661

lemma sum_card_product_fibers {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : Finset (X × Y)) :
    (∑ x, (Finset.univ.filter (fun y => (x, y) ∈ A)).card) = A.card := by
  classical
  calc
    (∑ x, (Finset.univ.filter (fun y => (x, y) ∈ A)).card) =
        ∑ x, ∑ y, if (x, y) ∈ A then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ z : X × Y, if z ∈ A then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type'
        (fun x y => if (x, y) ∈ A then (1 : ℕ) else 0)).symm
    _ = A.card := by simp

theorem finite_product_map_card_bound
    {X₁ X₂ Y₁ Y₂ C₁ C₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype C₁] [Fintype C₂]
    (Φ : X₁ → Y₁ → C₁) (Ψ : X₂ → Y₂ → C₂)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hsets₁ : ∀ (A : Finset X₁) (B : Finset Y₁) (D : Finset C₁),
      (∀ x ∈ A, ∀ y ∈ B, Φ x y ∈ D) →
      (A.card : ℝ) * (B.card : ℝ) ≤ M ^ 2 * (D.card : ℝ) ^ 2)
    (hsets₂ : ∀ (A : Finset X₂) (B : Finset Y₂) (D : Finset C₂),
      (∀ x ∈ A, ∀ y ∈ B, Ψ x y ∈ D) →
      (A.card : ℝ) * (B.card : ℝ) ≤ N ^ 2 * (D.card : ℝ) ^ 2)
    (A : Finset (X₁ × X₂)) (B : Finset (Y₁ × Y₂))
    (D : Finset (C₁ × C₂))
    (hcover : ∀ x ∈ A, ∀ y ∈ B,
      (Φ x.1 y.1, Ψ x.2 y.2) ∈ D) :
    (A.card : ℝ) * (B.card : ℝ) ≤
      (M * N) ^ 2 * (D.card : ℝ) ^ 2 := by
  classical
  let Af : X₁ → Finset X₂ :=
    fun x => Finset.univ.filter (fun u => (x, u) ∈ A)
  let Bf : Y₁ → Finset Y₂ :=
    fun y => Finset.univ.filter (fun v => (y, v) ∈ B)
  let Df : C₁ → Finset C₂ :=
    fun c => Finset.univ.filter (fun d => (c, d) ∈ D)
  have hcap : ∀ x y,
      Real.sqrt (((Af x).card : ℝ) * ((Bf y).card : ℝ)) ≤
        N * ((Df (Φ x y)).card : ℝ) := by
    intro x y
    apply (Real.sqrt_le_left (mul_nonneg hN (Nat.cast_nonneg _))).2
    have hf := hsets₂ (Af x) (Bf y) (Df (Φ x y)) (by
      intro u hu v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcover (x, u) (Finset.mem_filter.mp hu).2
          (y, v) (Finset.mem_filter.mp hv).2⟩)
    simpa only [mul_pow] using hf
  have hweighted := finite_weighted_cap_bound_of_card_bound
    Φ M hM hsets₁
    (fun x => ((Af x).card : ℝ))
    (fun y => ((Bf y).card : ℝ))
    (fun c => N * ((Df c).card : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun _ => mul_nonneg hN (Nat.cast_nonneg _)) hcap
  have hsumA : (∑ x, ((Af x).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast sum_card_product_fibers A
  have hsumB : (∑ y, ((Bf y).card : ℝ)) = (B.card : ℝ) := by
    exact_mod_cast sum_card_product_fibers B
  have hsumD : (∑ c, ((Df c).card : ℝ)) = (D.card : ℝ) := by
    exact_mod_cast sum_card_product_fibers D
  rw [hsumA, hsumB, ← Finset.mul_sum, hsumD] at hweighted
  calc
    (A.card : ℝ) * (B.card : ℝ) ≤
        M ^ 2 * (N * (D.card : ℝ)) ^ 2 := hweighted
    _ = (M * N) ^ 2 * (D.card : ℝ) ^ 2 := by ring

end Fleet661

namespace Fleet661

/-- A natural-number palette bound also bounds every finite covering palette. -/
lemma ringProductPalette_nat_bound_real_cover
    {R : Type*} [CommRing R] (M : ℕ)
    (hbound : ∀ A B : Finset (R × R),
      A.card * B.card ≤ M ^ 2 * (ringProductPalette A B).card ^ 2)
    (A B : Finset (R × R)) (D : Finset R)
    (hcover : ∀ a ∈ A, ∀ b ∈ B, ringProductDistance a b ∈ D) :
    (A.card : ℝ) * (B.card : ℝ) ≤ (M : ℝ) ^ 2 * (D.card : ℝ) ^ 2 := by
  have hsub : ringProductPalette A B ⊆ D := by
    intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_ringProductPalette_iff.mp hd
    exact hcover a ha b hb
  have hnat : A.card * B.card ≤ M ^ 2 * D.card ^ 2 :=
    (hbound A B).trans (Nat.mul_le_mul_left (M ^ 2)
      (Nat.pow_le_pow_left (Finset.card_le_card hsub) 2))
  exact_mod_cast hnat

lemma ringProductDistance_map
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : R × R) :
    ringProductDistance (f a.1, f a.2) (f b.1, f b.2) =
      f (ringProductDistance a b) := by
  simp [ringProductDistance]

lemma ringProductPalette_map
    {R S : Type*} [CommRing R] [CommRing S] [DecidableEq S]
    (f : R →+* S) (A B : Finset (R × R)) :
    ringProductPalette
        (A.image (fun a : R × R => (f a.1, f a.2)))
        (B.image (fun b : R × R => (f b.1, f b.2))) =
      (ringProductPalette A B).image f := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨a', ha', b', hb', hval⟩ := mem_ringProductPalette_iff.mp hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    exact Finset.mem_image.mpr
      ⟨ringProductDistance a b,
        mem_ringProductPalette_iff.mpr ⟨a, ha, b, hb, rfl⟩,
        (ringProductDistance_map f a b).symm.trans hval⟩
  · intro hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨a, ha, b, hb, hval⟩ := mem_ringProductPalette_iff.mp hc
    exact mem_ringProductPalette_iff.mpr
      ⟨(f a.1, f a.2),
        Finset.mem_image_of_mem (fun a : R × R => (f a.1, f a.2)) ha,
        (f b.1, f b.2),
        Finset.mem_image_of_mem (fun b : R × R => (f b.1, f b.2)) hb,
        (ringProductDistance_map f a b).trans (congrArg f hval)⟩

/-- Pull the palette inequality back along a ring equivalence. -/
theorem ringProductPalette_card_bound_of_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : ℕ)
    (hbound : ∀ A B : Finset (S × S),
      A.card * B.card ≤ M ^ 2 * (ringProductPalette A B).card ^ 2)
    (A B : Finset (R × R)) :
    A.card * B.card ≤ M ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  let f : R × R → S × S := fun a => (e a.1, e a.2)
  have hf : Function.Injective f := by
    intro a b hab
    apply Prod.ext
    · exact e.injective (congrArg (Prod.fst : S × S → S) hab)
    · exact e.injective (congrArg (Prod.snd : S × S → S) hab)
  have hA : (A.image f).card = A.card :=
    Finset.card_image_of_injective A hf
  have hB : (B.image f).card = B.card :=
    Finset.card_image_of_injective B hf
  have hpalette :
      (ringProductPalette (A.image f) (B.image f)).card =
        (ringProductPalette A B).card := by
    have he : Function.Injective (e.toRingHom : R → S) := by
      intro x y hxy
      exact e.injective hxy
    calc
      _ = ((ringProductPalette A B).image (e.toRingHom : R → S)).card :=
        congrArg Finset.card (ringProductPalette_map e.toRingHom A B)
      _ = (ringProductPalette A B).card :=
        Finset.card_image_of_injective _ he
  have h := hbound (A.image f) (B.image f)
  simpa only [hA, hB, hpalette] using h

/-- Regroup the two coordinates of a point in a product ring. -/
def ringPointProductEquiv (R S : Type*) :
    ((R × S) × (R × S)) ≃ ((R × R) × (S × S)) where
  toFun a := ((a.1.1, a.2.1), (a.1.2, a.2.2))
  invFun a := ((a.1.1, a.2.1), (a.1.2, a.2.2))
  left_inv := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl

/-- Tensorization for arbitrary subsets of the two-dimensional product ring. -/
theorem ringProductPalette_card_bound_prod
    {R S : Type*} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
    (M N : ℕ)
    (hR : ∀ A B : Finset (R × R),
      A.card * B.card ≤ M ^ 2 * (ringProductPalette A B).card ^ 2)
    (hS : ∀ A B : Finset (S × S),
      A.card * B.card ≤ N ^ 2 * (ringProductPalette A B).card ^ 2)
    (A B : Finset ((R × S) × (R × S))) :
    A.card * B.card ≤ (M * N) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  classical
  let e := ringPointProductEquiv R S
  let A' := A.image e
  let B' := B.image e
  have hcover : ∀ a ∈ A', ∀ b ∈ B',
      (ringProductDistance a.1 b.1, ringProductDistance a.2 b.2) ∈
        ringProductPalette A B := by
    intro u hu v hv
    obtain ⟨a, haA, hau⟩ := Finset.mem_image.mp
      (show u ∈ A.image
        (e : ((R × S) × (R × S)) → ((R × R) × (S × S))) from hu)
    obtain ⟨b, hbB, hbv⟩ := Finset.mem_image.mp
      (show v ∈ B.image
        (e : ((R × S) × (R × S)) → ((R × R) × (S × S))) from hv)
    rw [← hau, ← hbv]
    exact mem_ringProductPalette_iff.mpr ⟨a, haA, b, hbB, rfl⟩
  have h := finite_product_map_card_bound
    (fun a b : R × R => ringProductDistance a b)
    (fun a b : S × S => ringProductDistance a b)
    (M : ℝ) (N : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (ringProductPalette_nat_bound_real_cover M hR)
    (ringProductPalette_nat_bound_real_cover N hS)
    A' B' (ringProductPalette A B) hcover
  have hA : A'.card = A.card := Finset.card_image_of_injective A e.injective
  have hB : B'.card = B.card := Finset.card_image_of_injective B e.injective
  rw [hA, hB] at h
  exact_mod_cast h

/-- Coprime-modulus closure of the sharp product-palette inequality. -/
theorem zmod_ringProductPalette_card_bound_coprime
    (m n : ℕ) (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hcop : m.Coprime n)
    (hm : ∀ A B : Finset (ZMod m × ZMod m),
      A.card * B.card ≤ m ^ 2 * (ringProductPalette A B).card ^ 2)
    (hn : ∀ A B : Finset (ZMod n × ZMod n),
      A.card * B.card ≤ n ^ 2 * (ringProductPalette A B).card ^ 2)
    (A B : Finset (ZMod (m * n) × ZMod (m * n))) :
    A.card * B.card ≤ (m * n) ^ 2 * (ringProductPalette A B).card ^ 2 := by
  let : NeZero m := ⟨hm0⟩
  let : NeZero n := ⟨hn0⟩
  exact ringProductPalette_card_bound_of_ringEquiv
    (ZMod.chineseRemainder hcop) (m * n)
    (ringProductPalette_card_bound_prod m n hm hn) A B

end Fleet661

namespace Fleet661

theorem positive_modulus_ringProductPalette_card_mul_bound
    (M : ℕ) (hM : M ≠ 0)
    (A B : Finset (ZMod M × ZMod M)) :
    A.card * B.card ≤ M ^ 2 * (ringProductPalette A B).card ^ 2 := by
  have H : ∀ n : ℕ, n ≠ 0 →
      ∀ A B : Finset (ZMod n × ZMod n),
        A.card * B.card ≤ n ^ 2 * (ringProductPalette A B).card ^ 2 := by
    apply Nat.recOnPrimeCoprime
    · intro hzero
      exact False.elim (hzero rfl)
    · intro p e hp _ X Y
      exact prime_power_ringProductPalette_card_mul_bound p hp e X Y
    · intro m n hm hn hcop ihm ihn _ X Y
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      exact zmod_ringProductPalette_card_bound_coprime m n hm0 hn0 hcop
        (ihm hm0) (ihn hn0) X Y
  exact H M hM A B

end Fleet661

namespace Fleet661

open Filter Asymptotics

/-- An actual balanced configuration attains the natural-number minimum. -/
theorem minimalCrossDistances_attained
    (X : Type*) [MetricSpace X] [Infinite X] (n : ℕ) :
    ∃ A B : Finset X, A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card = Erdos661.minimalCrossDistances X n := by
  classical
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq X (2 * n)
  obtain ⟨A, hAP, hA⟩ := Finset.exists_subset_card_eq (show n ≤ P.card by omega)
  have hB : (P \ A).card = n := by
    rw [Finset.card_sdiff_of_subset hAP]
    omega
  exact Nat.sInf_mem (s := {m : ℕ | ∃ U V : Finset X,
    U.card = n ∧ V.card = n ∧ Disjoint U V ∧ (Erdos661.crossDistanceSet U V).card = m})
    ⟨_, A, P \ A, hA, hB, Finset.disjoint_sdiff, rfl⟩

/-- Trim two oversized disjoint colors independently without enlarging their palette. -/
theorem minimalCrossDistances_le_of_large_disjoint
    {X : Type*} [MetricSpace X] (n : ℕ) (A B : Finset X)
    (hA : n ≤ A.card) (hB : n ≤ B.card) (hAB : Disjoint A B) :
    Erdos661.minimalCrossDistances X n ≤ (Erdos661.crossDistanceSet A B).card := by
  classical
  obtain ⟨U, hUA, hU⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨V, hVB, hV⟩ := Finset.exists_subset_card_eq hB
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun _ hu hv =>
    Finset.disjoint_left.mp hAB (hUA hu) (hVB hv)
  have hmin : Erdos661.minimalCrossDistances X n ≤ (Erdos661.crossDistanceSet U V).card :=
    Nat.sInf_le ⟨U, V, hU, hV, hUV, rfl⟩
  exact hmin.trans (Finset.card_le_card (crossDistanceSet_mono hUA hVB))

/-- Monotonicity holds for every infinite metric space. -/
theorem minimalCrossDistances_monotone
    (X : Type*) [MetricSpace X] [Infinite X] :
    Monotone (Erdos661.minimalCrossDistances X) := by
  intro n m hnm
  obtain ⟨A, B, hA, hB, hAB, hcard⟩ := minimalCrossDistances_attained X m
  rw [← hcard]
  exact minimalCrossDistances_le_of_large_disjoint n A B
    (hnm.trans hA.ge) (hnm.trans hB.ge) hAB

/-- The Erdős scale grows by at most the oversampling factor on a capacity window. -/
theorem erdosScale_le_of_bounded_capacity
    (n m : ℕ) (C : ℝ) (hn : 2 ≤ n) (hnm : n ≤ m)
    (hC : 0 ≤ C) (hm : (m : ℝ) ≤ C * (n : ℝ)) :
    (m : ℝ) / Real.sqrt (Real.log (m : ℝ)) ≤
      C * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hs : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 (Real.log_pos hn1)
  have hsm : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (m : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hnm')
  calc
    _ ≤ (C * (n : ℝ)) / Real.sqrt (Real.log (m : ℝ)) :=
      div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _)
    _ ≤ (C * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Nat.cast_nonneg n)) hs hsm
    _ = _ := by ring

/-- Exact all-cardinality criterion. A construction may supply a nearby larger capacity
and oversized unequal colors. An unbounded gap between capacities is not assumed away. -/
theorem erdos661_iff_bounded_capacity_windows
    (C : ℝ) (hC : 1 ≤ C) :
    ((fun n : ℕ => (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) ↔
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (A B : Finset (EuclideanSpace ℝ (Fin 2))),
        n ≤ m ∧ (m : ℝ) ≤ C * (n : ℝ) ∧ m ≤ A.card ∧ m ≤ B.card ∧
        Disjoint A B ∧ ((Erdos661.crossDistanceSet A B).card : ℝ) ≤
          c * ((m : ℝ) / Real.sqrt (Real.log (m : ℝ))) := by
  classical
  constructor
  · intro hl c hc
    filter_upwards [hl.def hc] with n hn
    obtain ⟨A, B, hA, hB, hAB, hcard⟩ :=
      minimalCrossDistances_attained (EuclideanSpace ℝ (Fin 2)) n
    refine ⟨n, A, B, le_rfl, ?_, hA.ge, hB.ge, hAB, ?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) n)
    · rw [hcard]
      change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
        c * ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖ at hn
      simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))] using hn
  · intro hw
    apply Asymptotics.isLittleO_iff.mpr
    intro c hc
    have hC0 : 0 < C := by linarith
    have he : 0 < c / C := div_pos hc hC0
    filter_upwards [hw (c / C) he, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    obtain ⟨m, A, B, hnm, hcap, hA, hB, hAB, hpal⟩ := hn
    have hmin : (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ) ≤
        ((Erdos661.crossDistanceSet A B).card : ℝ) := by
      exact_mod_cast minimalCrossDistances_le_of_large_disjoint n A B
        (hnm.trans hA) (hnm.trans hB) hAB
    change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
        c * ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))]
    calc
      _ ≤ ((Erdos661.crossDistanceSet A B).card : ℝ) := hmin
      _ ≤ (c / C) * ((m : ℝ) / Real.sqrt (Real.log (m : ℝ))) := hpal
      _ ≤ (c / C) * (C * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (erdosScale_le_of_bounded_capacity n m C hn2 hnm hC0.le hcap) he.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC0.ne']

end Fleet661

namespace Fleet661

/-- The Euclidean point associated to a Gaussian integer coordinate pair. -/
noncomputable def integerPlanePoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

theorem integerPlanePoint_injective : Function.Injective integerPlanePoint := by
  intro p q h
  have hx : (p.1 : ℝ) = (q.1 : ℝ) :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  have hy : (p.2 : ℝ) = (q.2 : ℝ) :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
  exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)

def integerSquaredDelta (p q : ℤ × ℤ) : ℤ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

def integerCrossPalette (A B : Finset (ℤ × ℤ)) : Finset ℤ :=
  (A ×ˢ B).image fun p => integerSquaredDelta p.1 p.2

lemma integerPlanePoint_dist_sq (p q : ℤ × ℤ) :
    dist (integerPlanePoint p) (integerPlanePoint q) ^ 2 =
      (integerSquaredDelta p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist (p.1 : ℝ) (q.1 : ℝ) ^ 2 + dist (p.2 : ℝ) (q.2 : ℝ) ^ 2 =
    (integerSquaredDelta p q : ℝ)
  simp only [Real.dist_eq, sq_abs, integerSquaredDelta, Int.cast_add, Int.cast_pow, Int.cast_sub]

/-- The actual real palette is the square-root image of the integer palette. -/
theorem integer_crossDistanceSet_eq (A B : Finset (ℤ × ℤ)) :
    Erdos661.crossDistanceSet (A.image integerPlanePoint) (B.image integerPlanePoint) =
      (integerCrossPalette A B).image (fun t : ℤ => Real.sqrt (t : ℝ)) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_image.mpr
    refine ⟨integerSquaredDelta p q, Finset.mem_image.mpr
      ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, rfl⟩, ?_⟩
    rw [← integerPlanePoint_dist_sq, Real.sqrt_sq (dist_nonneg : 0 ≤
      dist (integerPlanePoint p) (integerPlanePoint q))]
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    apply Finset.mem_image.mpr
    refine ⟨(integerPlanePoint p, integerPlanePoint q), Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩, ?_⟩
    change dist (integerPlanePoint p) (integerPlanePoint q) =
      Real.sqrt (integerSquaredDelta p q : ℝ)
    rw [← integerPlanePoint_dist_sq, Real.sqrt_sq (dist_nonneg : 0 ≤
      dist (integerPlanePoint p) (integerPlanePoint q))]

theorem integer_crossDistanceSet_card (A B : Finset (ℤ × ℤ)) :
    (Erdos661.crossDistanceSet (A.image integerPlanePoint) (B.image integerPlanePoint)).card =
      (integerCrossPalette A B).card := by
  classical
  rw [integer_crossDistanceSet_eq]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hn (t : ℤ) (ht : t ∈ integerCrossPalette A B) : 0 ≤ (t : ℝ) := by
    obtain ⟨⟨p, q⟩, _, rfl⟩ := Finset.mem_image.mp ht
    change 0 ≤ (integerSquaredDelta p q : ℝ)
    rw [← integerPlanePoint_dist_sq]
    positivity
  have hxy := congrArg (fun z : ℝ => z ^ 2) he
  change Real.sqrt (x : ℝ) ^ 2 = Real.sqrt (y : ℝ) ^ 2 at hxy
  rw [Real.sq_sqrt (hn x hx), Real.sq_sqrt (hn y hy)] at hxy
  exact_mod_cast hxy

/-- Feed any exact integer cross-palette certificate into the canonical plane minimum. -/
theorem minimalCrossDistances_le_integerCrossPalette
    (n : ℕ) (A B : Finset (ℤ × ℤ)) (ha : n ≤ A.card) (hb : n ≤ B.card)
    (hab : Disjoint A B) :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n ≤
      (integerCrossPalette A B).card := by
  classical
  have hab' : Disjoint (A.image integerPlanePoint) (B.image integerPlanePoint) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hz'
    have hqp := integerPlanePoint_injective he
    exact Finset.disjoint_left.mp hab hp (hqp ▸ hq)
  have h := minimalCrossDistances_le_of_large_disjoint n
    (A.image integerPlanePoint) (B.image integerPlanePoint)
    (by simpa only [Finset.card_image_of_injective _ integerPlanePoint_injective] using ha)
    (by simpa only [Finset.card_image_of_injective _ integerPlanePoint_injective] using hb) hab'
  rwa [integer_crossDistanceSet_card] at h

def sevenSpectrumLeft : Finset (ℤ × ℤ) :=
  {(-5, -3), (-5, -1), (-4, -4), (-4, -2), (-4, 0), (-3, -3), (-3, -1), (-3, 1), (-2, -4), (-2, -2), (-2, 0), (-1, -3), (-1, -1), (-1, 1), (0, -2), (0, 0)}

def sevenSpectrumRight : Finset (ℤ × ℤ) :=
  {(-5, -2), (-5, 0), (-4, -3), (-4, -1), (-4, 1), (-3, -4), (-3, -2), (-3, 0), (-2, -3), (-2, -1), (-2, 1), (-1, -4), (-1, -2), (-1, 0), (0, -3), (0, -1)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem sevenSpectrum_certificate :
    sevenSpectrumLeft.card = 16 ∧ sevenSpectrumRight.card = 16 ∧
    Disjoint sevenSpectrumLeft sevenSpectrumRight ∧
    integerCrossPalette sevenSpectrumLeft sevenSpectrumRight = {1, 5, 9, 13, 17, 25, 29} := by
  decide

theorem minimalCrossDistances_16_le_7 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 16 ≤ 7 := by
  obtain ⟨ha, hb, hab, hpal⟩ := sevenSpectrum_certificate
  have h := minimalCrossDistances_le_integerCrossPalette 16
    sevenSpectrumLeft sevenSpectrumRight ha.ge hb.ge hab
  rw [hpal] at h
  exact h.trans (by decide)

def eightSpectrumLeft : Finset (ℤ × ℤ) :=
  {(-5, -5), (-5, -3), (-5, -1), (-4, -4), (-4, -2), (-4, 0), (-3, -5), (-3, -3), (-3, -1), (-2, -4), (-2, -2), (-2, 0), (-1, -5), (-1, -3), (-1, -1), (0, -4), (0, -2), (0, 0)}

def eightSpectrumRight : Finset (ℤ × ℤ) :=
  {(-5, -4), (-5, -2), (-5, 0), (-4, -5), (-4, -3), (-4, -1), (-3, -4), (-3, -2), (-3, 0), (-2, -5), (-2, -3), (-2, -1), (-1, -4), (-1, -2), (-1, 0), (0, -5), (0, -3), (0, -1)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem eightSpectrum_certificate :
    eightSpectrumLeft.card = 18 ∧ eightSpectrumRight.card = 18 ∧
    Disjoint eightSpectrumLeft eightSpectrumRight ∧
    integerCrossPalette eightSpectrumLeft eightSpectrumRight = {1, 5, 9, 13, 17, 25, 29, 41} := by
  decide

theorem minimalCrossDistances_18_le_8 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 18 ≤ 8 := by
  obtain ⟨ha, hb, hab, hpal⟩ := eightSpectrum_certificate
  have h := minimalCrossDistances_le_integerCrossPalette 18
    eightSpectrumLeft eightSpectrumRight ha.ge hb.ge hab
  rw [hpal] at h
  exact h.trans (by decide)

end Fleet661

namespace Fleet661

/-- An integer square grid rotated through 45 degrees; shifting by one flips its color. -/
def rotatedGridPoint (s : ℤ) (p : ℕ × ℕ) : ℤ × ℤ :=
  ((p.1 : ℤ) + (p.2 : ℤ) + s, (p.1 : ℤ) - (p.2 : ℤ))

def rotatedGrid (m : ℕ) (s : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).image (rotatedGridPoint s)

lemma rotatedGridPoint_injective (s : ℤ) : Function.Injective (rotatedGridPoint s) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (a : ℤ) + b + s = (c : ℤ) + d + s at hx
  change (a : ℤ) - b = (c : ℤ) - d at hy
  exact Prod.ext (by omega) (by omega)

theorem rotatedGrid_card (m : ℕ) (s : ℤ) : (rotatedGrid m s).card = (m+1)^2 := by
  rw [rotatedGrid, Finset.card_image_of_injective _ (rotatedGridPoint_injective s),
    Finset.card_product, Finset.card_range]
  ring

theorem rotatedGrid_disjoint (m : ℕ) : Disjoint (rotatedGrid m 0) (rotatedGrid m 1) := by
  apply Finset.disjoint_left.mpr
  intro z hz0 hz1
  obtain ⟨⟨a,b⟩, _, rfl⟩ := Finset.mem_image.mp hz0
  obtain ⟨⟨c,d⟩, _, he⟩ := Finset.mem_image.mp hz1
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (c : ℤ) + d + 1 = (a : ℤ) + b + 0 at hx
  change (c : ℤ) - d = (a : ℤ) - b at hy
  omega

/-- Count the represented integers, not their representations, in an explicit interval. -/
noncomputable def oddGaussianNormsUpTo (X : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Icc 0 X).filter fun t => t % 4 = 1 ∧ ∃ x y : ℤ, t = x^2 + y^2

lemma twice_mul_pred_multiple_four (u : ℤ) : ∃ k : ℤ, 2*u*(u-1) = 4*k := by
  by_cases he : u % 2 = 0
  · obtain ⟨v,hv⟩ : ∃ v : ℤ, u = 2*v := ⟨u/2, by omega⟩
    exact ⟨v*(u-1), by rw [hv]; ring⟩
  · obtain ⟨v,hv⟩ : ∃ v : ℤ, u = 2*v+1 := ⟨u/2, by omega⟩
    exact ⟨u*v, by rw [hv]; ring⟩

theorem rotatedGrid_palette_subset (m : ℕ) :
    integerCrossPalette (rotatedGrid m 0) (rotatedGrid m 1) ⊆
      oddGaussianNormsUpTo ((2*(m : ℤ)+1)^2) := by
  classical
  intro t ht
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨c,d⟩, hcd, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
  simp only [Finset.mem_range] at ha hb hc hd
  let u : ℤ := (a : ℤ) - c
  let v : ℤ := (b : ℤ) - d
  have hu : -(m : ℤ) ≤ u ∧ u ≤ (m : ℤ) := by dsimp [u]; omega
  have hv : -(m : ℤ) ≤ v ∧ v ≤ (m : ℤ) := by dsimp [v]; omega
  have hval : integerSquaredDelta (rotatedGridPoint 0 (a,b)) (rotatedGridPoint 1 (c,d)) =
      (u+v-1)^2+(u-v)^2 := by dsimp [integerSquaredDelta,rotatedGridPoint,u,v]; ring
  have hpoly : (u+v-1)^2+(u-v)^2 = 2*u*(u-1)+2*v*(v-1)+1 := by ring
  obtain ⟨j,hj⟩ := twice_mul_pred_multiple_four u
  obtain ⟨k,hk⟩ := twice_mul_pred_multiple_four v
  change integerSquaredDelta (rotatedGridPoint 0 (a,b)) (rotatedGridPoint 1 (c,d)) ∈ _
  rw [hval]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨by positivity, ?_⟩, ?_, u+v-1, u-v, rfl⟩
  · have hu' := mul_nonneg (show 0 ≤ (m : ℤ)+u by omega)
        (show 0 ≤ (m : ℤ)+1-u by omega)
    have hv' := mul_nonneg (show 0 ≤ (m : ℤ)+v by omega)
        (show 0 ≤ (m : ℤ)+1-v by omega)
    nlinarith
  · rw [hpoly,hj,hk]
    omega

/-- Construct disjoint configurations at every cardinality from the count of distinct
odd sums of two integer squares through the explicit threshold (2 floor(sqrt(n-1))+1)^2. -/
theorem minimalCrossDistances_le_oddGaussianNorms (n : ℕ) :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n ≤
      (oddGaussianNormsUpTo ((2*(((n-1).sqrt : ℕ) : ℤ)+1)^2)).card := by
  let m := (n-1).sqrt
  have hn : n ≤ (m+1)^2 := by
    have h := Nat.succ_le_succ_sqrt' (n-1)
    change n ≤ ((n-1).sqrt+1)^2
    omega
  have h0 : n ≤ (rotatedGrid m 0).card := (rotatedGrid_card m 0).symm ▸ hn
  have h1 : n ≤ (rotatedGrid m 1).card := (rotatedGrid_card m 1).symm ▸ hn
  exact (minimalCrossDistances_le_integerCrossPalette n _ _ h0 h1
    (rotatedGrid_disjoint m)).trans (Finset.card_le_card (rotatedGrid_palette_subset m))

end Fleet661

namespace Fleet661

/-- Dividing a sum of two squares by a positive sum of two squares preserves
representability whenever the quotient is an integer. -/
theorem nat_sum_two_squares_cancel_left {M s : ℕ} (hM : 0 < M)
    (hRepM : ∃ x y : ℕ, M = x ^ 2 + y ^ 2)
    (hRepMs : ∃ x y : ℕ, M * s = x ^ 2 + y ^ 2) :
    ∃ x y : ℕ, s = x ^ 2 + y ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨0, 0, by norm_num⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h4
  have hp := Nat.prime_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨hp⟩
  have hd : q ∣ M * s := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) M
  have hprod := Nat.eq_sq_add_sq_iff.mp hRepMs q
    (hp.mem_primeFactors hd (mul_ne_zero hM.ne' hs)) h4
  have hleft : Even (padicValNat q M) := by
    by_cases hdM : q ∣ M
    · exact Nat.eq_sq_add_sq_iff.mp hRepM q (hp.mem_primeFactors hdM hM.ne') h4
    · rw [padicValNat.eq_zero_of_not_dvd hdM]
      exact ⟨0, rfl⟩
  rw [padicValNat.mul hM.ne' hs] at hprod
  obtain ⟨a, ha⟩ := hleft
  obtain ⟨b, hb⟩ := hprod
  exact ⟨b - a, by omega⟩

/-- The represented naturals up to and including the cutoff, including zero. -/
def representedNatUpTo (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter fun s => ∃ x y : ℕ, s = x ^ 2 + y ^ 2

@[simp] lemma mem_representedNatUpTo {s X : ℕ} :
    s ∈ representedNatUpTo X ↔ s ≤ X ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2 := by
  simp [representedNatUpTo]

lemma dvd_integerSquaredDelta_of_dvd_origin_and_coords (M : ℤ) (a b : ℤ × ℤ)
    (ha : M ∣ a.1 ^ 2 + a.2 ^ 2) (hbx : M ∣ b.1) (hby : M ∣ b.2) :
    M ∣ integerSquaredDelta a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨u, hu⟩ := hbx
  obtain ⟨v, hv⟩ := hby
  refine ⟨k - 2 * a.1 * u - 2 * a.2 * v + M * (u ^ 2 + v ^ 2), ?_⟩
  rw [integerSquaredDelta, hu, hv]
  calc
    _ = (a.1 ^ 2 + a.2 ^ 2) +
        M * (-2 * a.1 * u - 2 * a.2 * v + M * (u ^ 2 + v ^ 2)) := by ring
    _ = _ := by rw [hk]; ring

/-- Every cross distance in the two lattice colors comes from a represented
quotient of its squared distance by the common modulus. -/
theorem integer_crossDistanceSet_card_le_represented_quotients
    (A B : Finset (ℤ × ℤ)) (M X : ℕ) (hM : 0 < M)
    (hRepM : ∃ x y : ℕ, M = x ^ 2 + y ^ 2)
    (hA : ∀ a ∈ A, (M : ℤ) ∣ a.1 ^ 2 + a.2 ^ 2)
    (hB : ∀ b ∈ B, (M : ℤ) ∣ b.1 ∧ (M : ℤ) ∣ b.2)
    (hX : ∀ a ∈ A, ∀ b ∈ B, integerSquaredDelta a b ≤ (M : ℤ) * (X : ℤ)) :
    (Erdos661.crossDistanceSet (A.image integerPlanePoint) (B.image integerPlanePoint)).card ≤
      (representedNatUpTo X).card := by
  classical
  rw [integer_crossDistanceSet_card]
  let f : ℕ → ℤ := fun t => (M : ℤ) * (t : ℤ)
  calc
    (integerCrossPalette A B).card ≤ ((representedNatUpTo X).image f).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨hu, hv⟩ := hB b hb
      obtain ⟨k, hk⟩ := dvd_integerSquaredDelta_of_dvd_origin_and_coords (M : ℤ) a b
        (hA a ha) hu hv
      have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      have hz0 : 0 ≤ integerSquaredDelta a b := by
        unfold integerSquaredDelta
        positivity
      have hk0 : 0 ≤ k := by
        by_contra! hneg
        have hbad := mul_neg_of_pos_of_neg hMpos hneg
        omega
      have hkX : k ≤ (X : ℤ) := by
        by_contra! hgt
        have hbad := mul_lt_mul_of_pos_left hgt hMpos
        have hzX := hX a ha b hb
        omega
      have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
      have hRep : ∃ x y : ℕ, M * k.toNat = x ^ 2 + y ^ 2 := by
        refine ⟨(a.1 - b.1).natAbs, (a.2 - b.2).natAbs, ?_⟩
        have hInt : (M : ℤ) * (k.toNat : ℤ) =
            ((a.1 - b.1).natAbs : ℤ) ^ 2 + ((a.2 - b.2).natAbs : ℤ) ^ 2 := by
          rw [hkcast, ← hk]
          simp only [integerSquaredDelta, Int.natCast_natAbs, sq_abs]
        exact_mod_cast hInt
      refine Finset.mem_image.mpr ⟨k.toNat, mem_representedNatUpTo.mpr
        ⟨by omega, nat_sum_two_squares_cancel_left hM hRepM hRep⟩, ?_⟩
      change (M : ℤ) * (k.toNat : ℤ) = integerSquaredDelta a b
      rw [hkcast, hk]
    _ ≤ _ := Finset.card_image_le

end Fleet661

namespace Fleet661

/-- For opposite colors inside a common disk with half-integral center, the doubled-coordinate
radius bound also bounds the squared distance between any two points. -/
theorem integerSquaredDelta_le_of_doubled_disk (p q : ℤ × ℤ) (c d R : ℤ)
    (hp : (2*p.1-c)^2 + (2*p.2-d)^2 ≤ R)
    (hq : (2*q.1-c)^2 + (2*q.2-d)^2 ≤ R) :
    integerSquaredDelta p q ≤ R := by
  unfold integerSquaredDelta
  nlinarith [sq_nonneg (p.1+q.1-c), sq_nonneg (p.2+q.2-d)]

/-- Certify a plane bound using only membership in an explicit list of squared
lengths; computing the full finite-set image is unnecessary. -/
theorem minimalCrossDistances_le_list_palette (n : ℕ) (a b : List (ℤ × ℤ)) (s : List ℤ)
    (ha : n ≤ a.toFinset.card) (hb : n ≤ b.toFinset.card)
    (hab : Disjoint a.toFinset b.toFinset)
    (hs : ∀ p ∈ a, ∀ q ∈ b, integerSquaredDelta p q ∈ s) :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n ≤ s.toFinset.card := by
  apply (minimalCrossDistances_le_integerCrossPalette n a.toFinset b.toFinset ha hb hab).trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  have hp' : p ∈ a := by simpa using hp
  have hq' : q ∈ b := by simpa using hq
  simpa using hs p hp' q hq'

def compact64A : List (ℤ × ℤ) :=
  [(0, 0), (1, 1), (-1, 1), (0, 2), (1, -1), (2, 0), (-1, -1), (2, 2), (-2, 0), (0, -2), (1, 3), (3, 1), (-2, 2), (-1, 3), (2, -2), (3, -1), (-3, 1), (-2, -2), (0, 4), (1, -3), (3, 3), (4, 0), (-3, -1), (-1, -3), (2, 4), (4, 2), (-3, 3), (-2, 4), (3, -3), (4, -2), (-4, 0), (0, -4), (1, 5), (5, 1), (-4, 2), (-1, 5), (2, -4), (5, -1), (-3, -3), (4, 4), (-4, -2), (-2, -4), (3, 5), (5, 3), (-5, 1), (0, 6), (1, -5), (6, 0), (-5, -1), (-4, 4), (-3, 5), (-1, -5), (2, 6), (4, -4), (5, -3), (6, 2), (-5, 3), (-2, 6), (-4, -4), (5, 5), (-6, 0), (-5, -3), (1, 7), (4, 6)]

def compact64B : List (ℤ × ℤ) :=
  [(0, 1), (1, 0), (-1, 0), (0, -1), (1, 2), (2, 1), (-1, 2), (2, -1), (-2, 1), (0, 3), (1, -2), (3, 0), (-2, -1), (-1, -2), (2, 3), (3, 2), (-3, 0), (-2, 3), (0, -3), (1, 4), (3, -2), (4, 1), (-3, 2), (-1, 4), (2, -3), (4, -1), (-3, -2), (-2, -3), (3, 4), (4, 3), (-4, 1), (0, 5), (1, -4), (5, 0), (-4, -1), (-1, -4), (2, 5), (5, 2), (-3, 4), (4, -3), (-4, 3), (-2, 5), (3, -4), (5, -2), (-5, 0), (0, -5), (1, 6), (6, 1), (-5, 2), (-4, -3), (-3, -4), (-1, 6), (2, -5), (4, 5), (5, 4), (6, -1), (-5, -2), (3, 6), (-4, 5), (5, -4), (-6, 1), (-5, 4), (-3, 6), (0, 7)]

def compact64S : List ℤ :=
  [1, 5, 9, 13, 17, 25, 29, 37, 41, 45, 49, 53, 61, 65, 73, 81, 85, 89, 97, 101, 109, 113, 117, 121, 125, 137, 145, 149]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem compact64_certificate :
    64 ≤ compact64A.toFinset.card ∧ 64 ≤ compact64B.toFinset.card ∧
    Disjoint compact64A.toFinset compact64B.toFinset ∧
    (∀ p ∈ compact64A, ∀ q ∈ compact64B, integerSquaredDelta p q ∈ compact64S) ∧
    compact64S.toFinset.card = 28 := by
  decide

theorem minimalCrossDistances_64_le_28 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 64 ≤ 28 := by
  obtain ⟨ha,hb,hab,hs,hcard⟩ := compact64_certificate
  exact hcard ▸ minimalCrossDistances_le_list_palette 64 compact64A compact64B compact64S ha hb hab hs

end Fleet661

namespace Fleet661

theorem int_sq_mod_four_parity (z : ℤ) : z^2 % 4 = z % 2 := by
  let u := z / 2
  by_cases he : z % 2 = 0
  · have hz : z = 2*u := by dsimp [u]; omega
    rw [hz]
    have h : (2*u)^2 = 4*(u^2) := by ring
    rw [h]
    omega
  · have hz : z = 2*u + 1 := by dsimp [u]; omega
    rw [hz]
    have h : (2*u+1)^2 = 4*(u^2+u)+1 := by ring
    rw [h]
    omega

theorem integerSquaredDelta_mod_four_of_opposite (p q : ℤ × ℤ)
    (hp : (p.1+p.2)%2 = 0) (hq : (q.1+q.2)%2 = 1) :
    integerSquaredDelta p q % 4 = 1 := by
  unfold integerSquaredDelta
  rw [Int.add_emod, int_sq_mod_four_parity, int_sq_mod_four_parity]
  omega

/-- Select one checkerboard color in a closed disk, with its center given in
doubled coordinates so the center may lie halfway between integer points. -/
def integerDiskColor (box : Finset (ℤ × ℤ)) (c d R e : ℤ) : Finset (ℤ × ℤ) :=
  box.filter fun p => (2*p.1-c)^2 + (2*p.2-d)^2 ≤ R ∧ (p.1+p.2)%2 = e

theorem minimalCrossDistances_le_disk_odd_norms (n : ℕ) (box : Finset (ℤ × ℤ))
    (c d R : ℤ)
    (ha : n ≤ (integerDiskColor box c d R 0).card)
    (hb : n ≤ (integerDiskColor box c d R 1).card) :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n ≤
      (oddGaussianNormsUpTo R).card := by
  classical
  let A := integerDiskColor box c d R 0
  let B := integerDiskColor box c d R 1
  have hmem {p : ℤ × ℤ} {e : ℤ} (hp : p ∈ integerDiskColor box c d R e) :
      (2*p.1-c)^2 + (2*p.2-d)^2 ≤ R ∧ (p.1+p.2)%2 = e :=
    (Finset.mem_filter.mp hp).2
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have he := (hmem (e := 0) hp).2
    have ho := (hmem (e := 1) hq).2
    omega
  apply (minimalCrossDistances_le_integerCrossPalette n A B ha hb hdis).trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨hpR,hpe⟩ := hmem (e := 0) hp
  obtain ⟨hqR,hqo⟩ := hmem (e := 1) hq
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_,integerSquaredDelta_le_of_doubled_disk p q c d R hpR hqR⟩,
    integerSquaredDelta_mod_four_of_opposite p q hpe hqo, p.1-q.1, p.2-q.2, rfl⟩
  change 0 ≤ (p.1-q.1)^2+(p.2-q.2)^2
  positivity

def compact100A : List (ℤ × ℤ) :=
  [(0, 0), (1, 1), (-1, 1), (0, 2), (1, -1), (2, 0), (-1, -1), (2, 2), (-2, 0), (0, -2), (1, 3), (3, 1), (-2, 2), (-1, 3), (2, -2), (3, -1), (-3, 1), (-2, -2), (0, 4), (1, -3), (3, 3), (4, 0), (-3, -1), (-1, -3), (2, 4), (4, 2), (-3, 3), (-2, 4), (3, -3), (4, -2), (-4, 0), (0, -4), (1, 5), (5, 1), (-4, 2), (-1, 5), (2, -4), (5, -1), (-3, -3), (4, 4), (-4, -2), (-2, -4), (3, 5), (5, 3), (-5, 1), (0, 6), (1, -5), (6, 0), (-5, -1), (-4, 4), (-3, 5), (-1, -5), (2, 6), (4, -4), (5, -3), (6, 2), (-5, 3), (-2, 6), (3, -5), (6, -2), (-4, -4), (5, 5), (-6, 0), (-5, -3), (-3, -5), (0, -6), (1, 7), (4, 6), (6, 4), (7, 1), (-6, 2), (-1, 7), (2, -6), (7, -1), (-6, -2), (-2, -6), (3, 7), (7, 3), (-5, 5), (-4, 6), (5, -5), (6, -4), (-6, 4), (-3, 7), (4, -6), (7, -3), (-7, 1), (0, 8), (1, -7), (8, 0), (-7, -1), (-1, -7), (2, 8), (8, 2), (-5, -5), (6, 6), (-6, -4), (-4, -6), (5, 7), (7, 5)]

def compact100B : List (ℤ × ℤ) :=
  [(0, 1), (1, 0), (-1, 0), (0, -1), (1, 2), (2, 1), (-1, 2), (2, -1), (-2, 1), (0, 3), (1, -2), (3, 0), (-2, -1), (-1, -2), (2, 3), (3, 2), (-3, 0), (-2, 3), (0, -3), (1, 4), (3, -2), (4, 1), (-3, 2), (-1, 4), (2, -3), (4, -1), (-3, -2), (-2, -3), (3, 4), (4, 3), (-4, 1), (0, 5), (1, -4), (5, 0), (-4, -1), (-1, -4), (2, 5), (5, 2), (-3, 4), (4, -3), (-4, 3), (-2, 5), (3, -4), (5, -2), (-5, 0), (0, -5), (1, 6), (6, 1), (-5, 2), (-4, -3), (-3, -4), (-1, 6), (2, -5), (4, 5), (5, 4), (6, -1), (-5, -2), (-2, -5), (3, 6), (6, 3), (-4, 5), (5, -4), (-6, 1), (-5, 4), (-3, 6), (0, 7), (1, -6), (4, -5), (6, -3), (7, 0), (-6, -1), (-1, -6), (2, 7), (7, 2), (-6, 3), (-2, 7), (3, -6), (7, -2), (-5, -4), (-4, -5), (5, 6), (6, 5), (-6, -3), (-3, -6), (4, 7), (7, 4), (-7, 0), (0, -7), (1, 8), (8, 1), (-7, 2), (-1, 8), (2, -7), (8, -1), (-5, 6), (6, -5), (-6, 5), (-4, 7), (5, -6), (7, -4)]

def compact100S : List ℤ :=
  [1, 5, 9, 13, 17, 25, 29, 37, 41, 45, 49, 53, 61, 65, 73, 81, 85, 89, 97, 101, 109, 113, 117, 121, 125, 137, 145, 149, 153, 157, 169, 173, 181, 185, 193, 197, 205, 221, 225, 229, 233]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem compact100_certificate :
    100 ≤ compact100A.toFinset.card ∧ 100 ≤ compact100B.toFinset.card ∧
    Disjoint compact100A.toFinset compact100B.toFinset ∧
    (∀ p ∈ compact100A, ∀ q ∈ compact100B, integerSquaredDelta p q ∈ compact100S) ∧
    compact100S.toFinset.card = 41 := by
  decide

theorem minimalCrossDistances_100_le_41 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 100 ≤ 41 := by
  obtain ⟨ha,hb,hab,hs,hcard⟩ := compact100_certificate
  exact hcard ▸ minimalCrossDistances_le_list_palette 100 compact100A compact100B compact100S ha hb hab hs

end Fleet661

namespace Fleet661

open Filter Asymptotics

theorem oddGaussianNormsUpTo_card_le_represented {U : ℤ} {X : ℕ} (hUX : U ≤ (X : ℤ)) :
    (oddGaussianNormsUpTo U).card ≤ (representedNatUpTo X).card := by
  classical
  apply Finset.card_le_card_of_injOn Int.toNat
  · intro z hz
    obtain ⟨hint, _, u, v, hval⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0, hu⟩ := Finset.mem_Icc.mp hint
    apply mem_representedNatUpTo.mpr
    refine ⟨by omega, u.natAbs, v.natAbs, ?_⟩
    have he : (z.toNat : ℤ) = ((u.natAbs : ℤ))^2 + ((v.natAbs : ℤ))^2 := by
      simpa only [Int.toNat_of_nonneg h0, Int.natCast_natAbs, sq_abs] using hval
    exact_mod_cast he
  · intro x hx y hy hxy
    have hx0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hy0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    omega

/-- A linear upper cutoff for the natural numbers that represent squared distances
in the explicit balanced, all-cardinality construction. -/
theorem minimalCrossDistances_le_represented_nine (n : ℕ) (hn : 1 ≤ n) :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n ≤
      (representedNatUpTo (9*n)).card := by
  apply (minimalCrossDistances_le_oddGaussianNorms n).trans
  apply oddGaussianNormsUpTo_card_le_represented
  let m := (n-1).sqrt
  have hs : m^2 ≤ n := (Nat.sqrt_le' (n-1)).trans (Nat.sub_le n 1)
  have hm : m ≤ n := (Nat.sqrt_le_self (n-1)).trans (Nat.sub_le n 1)
  have hs' : (m : ℤ)^2 ≤ (n : ℤ) := by exact_mod_cast hs
  have hm' : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  change (2*(m : ℤ)+1)^2 ≤ ((9*n : ℕ) : ℤ)
  push_cast
  nlinarith

/-- Bound the count of represented numbers by grouping their quotients and remainders. -/
theorem representedNatUpTo_card_le_residue_blocks (X Q : ℕ) (R : Finset ℕ)
    (hR : ∀ t : ℕ, (∃ x y : ℕ, t = x^2+y^2) → t % Q ∈ R) :
    (representedNatUpTo X).card ≤ (X/Q+1)*R.card := by
  classical
  calc
    _ ≤ ((Finset.range (X/Q+1)) ×ˢ R).card := by
      apply Finset.card_le_card_of_injOn (fun t : ℕ => (t/Q,t%Q))
      · intro t ht
        obtain ⟨htX, hrep⟩ := mem_representedNatUpTo.mp ht
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right htX)),hR t hrep⟩
      · intro x hx y hy he
        have hdiv : x/Q = y/Q := congrArg Prod.fst he
        have hmod : x%Q = y%Q := congrArg Prod.snd he
        calc
          x = x%Q+Q*(x/Q) := (Nat.mod_add_div x Q).symm
          _ = y%Q+Q*(y/Q) := by rw [hdiv,hmod]
          _ = y := Nat.mod_add_div y Q
    _ = _ := by simp

/-- Arbitrarily sparse periodic covers for all represented norms imply genuine
sublinear growth of the canonical balanced plane minimum. -/
theorem minimalCrossDistances_isLittleO_linear_of_residue_covers
    (hcovers : ∀ δ : ℝ, 0 < δ → ∃ (Q : ℕ) (R : Finset ℕ), 0 < Q ∧
      (R.card : ℝ) ≤ δ*(Q : ℝ) ∧
      ∀ t : ℕ, (∃ x y : ℕ, t = x^2+y^2) → t % Q ∈ R) :
    (fun n : ℕ => (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  obtain ⟨Q,R,_,hr,hcov⟩ := hcovers (c/10) (by positivity)
  filter_upwards [eventually_ge_atTop Q,eventually_ge_atTop (1 : ℕ)] with n hQn hn
  have hb := (minimalCrossDistances_le_represented_nine n hn).trans
    (representedNatUpTo_card_le_residue_blocks (9*n) Q R hcov)
  have hspanN : ((9*n)/Q+1)*Q ≤ 10*n := by
    rw [Nat.add_mul,one_mul]
    have h := Nat.div_mul_le_self (9*n) Q
    omega
  have hspan : (((9*n)/Q+1 : ℕ) : ℝ)*(Q:ℝ) ≤ 10*(n:ℝ) := by exact_mod_cast hspanN
  change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤ c*‖(n:ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (((9*n)/Q+1 : ℕ) : ℝ)*(R.card:ℝ) := by exact_mod_cast hb
    _ ≤ (((9*n)/Q+1 : ℕ) : ℝ)*((c/10)*(Q:ℝ)) :=
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    _ = (c/10)*((((9*n)/Q+1 : ℕ) : ℝ)*(Q:ℝ)) := by ring
    _ ≤ (c/10)*(10*(n:ℝ)) := mul_le_mul_of_nonneg_left hspan (by positivity)
    _ = c*(n:ℝ) := by ring

end Fleet661

namespace Fleet661

/-- An inert rational prime dividing a sum of two natural squares divides it twice. -/
theorem prime_sq_dvd_of_dvd_sum_two_squares {t p : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3)
    (ht : ∃ x y : ℕ, t = x ^ 2 + y ^ 2) (h : p ∣ t) :
    p ^ 2 ∣ t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact dvd_zero _
  let : Fact p.Prime := ⟨hp⟩
  have hmem : p ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, ht0⟩
  obtain ⟨k, hk⟩ := Nat.eq_sq_add_sq_iff.mp ht p hmem hmod
  have hpos : 1 ≤ padicValNat p t := one_le_padicValNat_of_dvd ht0 h
  apply (padicValNat_dvd_iff_le (p := p) ht0).2
  omega


def squareResidueLocalMask (p : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (p ^ 2)).filter (fun r => (p ^ 2).Coprime r))

theorem squareResidueLocalMask_card_le {p : ℕ} (hp : p.Prime) :
    (squareResidueLocalMask p).card ≤ p ^ 2 - p + 1 := by
  unfold squareResidueLocalMask
  refine (Finset.card_insert_le _ _).trans ?_
  rw [← Nat.totient_eq_card_coprime, Nat.totient_prime_pow_succ hp 1, pow_one,
    Nat.mul_sub_left_distrib, mul_one, pow_two]

theorem mod_mem_squareResidueLocalMask {p t : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (ht : ∃ x y : ℕ, t = x ^ 2 + y ^ 2) :
    t % (p ^ 2) ∈ squareResidueLocalMask p := by
  by_cases h : p ∣ t
  · rw [Nat.mod_eq_zero_of_dvd (prime_sq_dvd_of_dvd_sum_two_squares hp hmod ht h)]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hpm
    apply h
    exact (Nat.dvd_mod_iff (show p ∣ p ^ 2 by rw [pow_two]; exact dvd_mul_right _ _)).mp hpm

end Fleet661

namespace Fleet661

/-- The scalar period for the finite sum-of-two-squares sieve. -/
def squareSievePeriod (P : Finset ℕ) : ℕ := ∏ p ∈ P, p ^ 2

/-- Residues in the period that satisfy all the local square-prime tests. -/
noncomputable def squareSieveMask (P : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (squareSievePeriod P)).filter
    (fun t => ∀ p ∈ P, t % (p ^ 2) ∈ squareResidueLocalMask p)

lemma mem_squareSieveMask {P : Finset ℕ} {t : ℕ} :
    t ∈ squareSieveMask P ↔
      t < squareSievePeriod P ∧ ∀ p ∈ P, t % (p ^ 2) ∈ squareResidueLocalMask p := by
  classical
  simp only [squareSieveMask, Finset.mem_filter, Finset.mem_range]

lemma squareSieveMask_subset_range (P : Finset ℕ) :
    squareSieveMask P ⊆ Finset.range (squareSievePeriod P) := by
  intro t ht
  exact Finset.mem_range.mpr (mem_squareSieveMask.mp ht).1

lemma squareSievePeriod_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < squareSievePeriod P := by
  exact Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2

lemma squareSieveFactor_dvd_period {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    p ^ 2 ∣ squareSievePeriod P :=
  Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp

/-- Every represented natural lands in the simultaneous sieve mask. -/
theorem mod_mem_squareSieveMask {P : Finset ℕ} {t : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3)
    (ht : ∃ x y : ℕ, t = x ^ 2 + y ^ 2) :
    t % squareSievePeriod P ∈ squareSieveMask P := by
  apply mem_squareSieveMask.mpr
  refine ⟨Nat.mod_lt _ (squareSievePeriod_pos fun p hp => (hP p hp).1), ?_⟩
  intro p hp
  rw [Nat.mod_mod_of_dvd t (squareSieveFactor_dvd_period hp)]
  exact mod_mem_squareResidueLocalMask (hP p hp).1 (hP p hp).2 ht

lemma squareSieveMask_insert_card_le {p : ℕ} {P : Finset ℕ} (hpP : p ∉ P)
    (hp : p.Prime) (hP : ∀ q ∈ P, Nat.Prime q) :
    (squareSieveMask (insert p P)).card ≤
      (squareResidueLocalMask p).card * (squareSieveMask P).card := by
  classical
  have hcop : (p ^ 2).Coprime (squareSievePeriod P) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.coprime_pow_primes 2 2 hp (hP q hq)
    intro he
    subst q
    exact hpP hq
  have hper : squareSievePeriod (insert p P) = p ^ 2 * squareSievePeriod P := by
    simp only [squareSievePeriod, Finset.prod_insert hpP]
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun r : ℕ => (r % (p ^ 2), r % squareSievePeriod P))
  · intro r hr
    have hall := (mem_squareSieveMask.mp hr).2
    apply Finset.mem_product.mpr
    refine ⟨hall p (Finset.mem_insert_self p P), mem_squareSieveMask.mpr ?_⟩
    refine ⟨Nat.mod_lt _ (squareSievePeriod_pos hP), ?_⟩
    intro q hq
    rw [Nat.mod_mod_of_dvd r (squareSieveFactor_dvd_period hq)]
    exact hall q (Finset.mem_insert_of_mem hq)
  · intro r hr s hs he
    have h₁ := congrArg (Prod.fst : ℕ × ℕ → ℕ) he
    have h₂ := congrArg (Prod.snd : ℕ × ℕ → ℕ) he
    change r % (p ^ 2) = s % (p ^ 2) at h₁
    change r % squareSievePeriod P = s % squareSievePeriod P at h₂
    have hmod : Nat.ModEq (p ^ 2 * squareSievePeriod P) r s :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h₁, h₂⟩
    apply hmod.eq_of_lt_of_lt
    · simpa only [hper] using (mem_squareSieveMask.mp hr).1
    · simpa only [hper] using (mem_squareSieveMask.mp hs).1

/-- A full period contains at most the product of the one-prime capacities. -/
theorem squareSieveMask_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (squareSieveMask P).card ≤ ∏ p ∈ P, (p ^ 2 - p + 1) := by
  classical
  revert hP
  induction P using Finset.induction_on with
  | empty =>
    intro _
    calc
      (squareSieveMask ∅).card ≤ (Finset.range (squareSievePeriod ∅)).card :=
        Finset.card_le_card (squareSieveMask_subset_range ∅)
      _ = _ := by simp [squareSievePeriod]
  | @insert p P hpP ih =>
    intro hpAll
    have hp := hpAll p (Finset.mem_insert_self p P)
    have hP : ∀ q ∈ P, Nat.Prime q := fun q hq => hpAll q (Finset.mem_insert_of_mem hq)
    calc
      (squareSieveMask (insert p P)).card ≤
          (squareResidueLocalMask p).card * (squareSieveMask P).card :=
        squareSieveMask_insert_card_le hpP hp hP
      _ ≤ (p ^ 2 - p + 1) * ∏ q ∈ P, (q ^ 2 - q + 1) :=
        Nat.mul_le_mul (squareResidueLocalMask_card_le hp) (ih hP)
      _ = _ := by rw [Finset.prod_insert hpP]

end Fleet661


namespace Fleet661

open Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology BigOperators

theorem ap_scaled_log_le_inv {x t : ℝ} (hx : 0 < x) :
    t * (Real.log x / x ^ (1 + t)) ≤ 1 / x := by
  rw [Real.rpow_add hx, Real.rpow_one, ← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos hx (Real.rpow_pos_of_pos hx _)) hx).2
  have h : t * Real.log x ≤ x ^ t := by
    rw [Real.rpow_def_of_pos hx]
    linarith [Real.add_one_le_exp (Real.log x * t)]
  calc
    t * Real.log x * x ≤ x ^ t * x := mul_le_mul_of_nonneg_right h hx.le
    _ = 1 * (x * x ^ t) := by ring

theorem not_summable_prime_three_mod_four_reciprocals :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 4 = 3 then 1 / (n : ℝ) else 0) := by
  classical
  intro hsum
  let a : ZMod 4 := 3
  let V : ℕ → ℝ := residueClass a
  let w : ℕ → ℝ := fun n => if n.Prime ∧ n % 4 = 3 then 1 / (n : ℝ) else 0
  let e : ℕ → ℝ := fun n => (if n.Prime then 0 else V n) / (n : ℝ)
  let F : ℝ → ℕ → ℝ := fun t n => t * (V n / (n : ℝ) ^ (1 + t))
  have hV (n : ℕ) : 0 ≤ V n := residueClass_nonneg a n
  have hw : Summable w := hsum
  have he : Summable e := summable_residueClass_non_primes_div a
  have hmem (n : ℕ) : (n : ZMod 4) = a ↔ n % 4 = 3 := by
    simpa only [a, Nat.cast_ofNat, Nat.reduceMod] using ZMod.natCast_eq_natCast_iff' n 3 4
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpoint (n : ℕ) : Tendsto (fun t => F t n) (𝓝[>] 0) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      simp [F, V]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hc : ContinuousAt (fun t : ℝ => t * (V n / (n : ℝ) ^ (1 + t))) 0 := by
      fun_prop (disch := positivity)
    simpa only [F, zero_mul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n, ‖F t n‖ ≤ w n + e n := by
    filter_upwards [htpos, htlt] with t ht ht'
    intro n
    have hF : 0 ≤ F t n := mul_nonneg ht.le (div_nonneg (hV n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    by_cases hp : n.Prime
    · by_cases hr : n % 4 = 3
      · have hlog : V n ≤ Real.log (n : ℝ) := (residueClass_le a n).trans vonMangoldt_le_log
        have hn : 0 < (n : ℝ) := by exact_mod_cast hp.pos
        calc
          F t n ≤ t * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + t)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hn.le _)) ht.le
          _ ≤ 1 / (n : ℝ) := ap_scaled_log_le_inv hn
          _ = w n + e n := by simp [w, e, hp, hr]
      · have hnot : (n : ZMod 4) ≠ a := fun hh => hr ((hmem n).mp hh)
        have hz : V n = 0 := by
          apply Set.indicator_of_notMem
          exact hnot
        simp [F, w, e, hp, hr, hz]
    · simp only [w, e, hp, false_and, ↓reduceIte, zero_add]
      by_cases hn : n = 0
      · subst n
        simp [F, V]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hden : (n : ℝ) ≤ (n : ℝ) ^ (1 + t) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + t by linarith))
      calc
        F t n ≤ V n / (n : ℝ) ^ (1 + t) :=
          mul_le_of_le_one_left (div_nonneg (hV n) (Real.rpow_nonneg hn'.le _)) ht'.le
        _ ≤ V n / (n : ℝ) := div_le_div_of_nonneg_left (hV n) hn' hden
  have hlim : Tendsto (fun t => ∑' n, F t n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ))
        (bound := fun n => w n + e n) (hw.add he) hpoint hdom)
  have hunit : IsUnit a := by
    have ha : a = -1 := by decide
    rw [ha]
    exact isUnit_one.neg
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound hunit
  have hlin : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto (fun _ : ℝ => C) (𝓝[>] 0) (𝓝 C) := tendsto_const_nhds
    have hmul : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 ((0:ℝ)*C)) := hid.mul hconst
    simpa only [zero_mul] using hmul
  have hfinal : Tendsto (fun t => (∑' n, F t n) + t*C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using hlim.add hlin
  have hbad : (Nat.totient 4 : ℝ)⁻¹ ≤ 0 := by
    apply ge_of_tendsto hfinal
    filter_upwards [htpos, htlt] with t ht ht'
    have hx : 1 + t ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hh := hC hx
    rw [add_sub_cancel_left] at hh
    have hh' := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp hh)
    simp only [F, tsum_mul_left]
    dsimp only [V]
    linarith [hh']
  norm_num [show Nat.totient 4 = 2 by decide] at hbad

theorem exists_prime_three_mod_four_reciprocal_sum_gt (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 3) ∧ C < ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  let w : ℕ → ℝ := fun p => if p.Prime ∧ p % 4 = 3 then 1 / (p : ℝ) else 0
  have hn : ¬ Summable w := not_summable_prime_three_mod_four_reciprocals
  have hw : 0 ≤ w := by
    intro n
    dsimp only [w]
    split <;> positivity
  have hu : ∃ T : Finset ℕ, C < ∑ n ∈ T, w n := by
    by_contra! hh
    exact hn (summable_of_sum_le hw hh)
  obtain ⟨T, hT⟩ := hu
  refine ⟨T.filter (fun p => p.Prime ∧ p % 4 = 3), fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  simpa only [Finset.sum_filter] using hT

theorem exists_prime_three_mod_four_sieve_product_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 3) ∧
      (∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ)^2)) < ε := by
  classical
  obtain ⟨S, hS, hlarge⟩ := exists_prime_three_mod_four_reciprocal_sum_gt (-2 * Real.log ε)
  let g : ℕ → ℝ := fun p => ((p : ℝ) - 1) / (p : ℝ)^2
  have hloc (p : ℕ) (hp : p ∈ S) : (1 / (p : ℝ)) / 2 ≤ g p ∧ g p ≤ 1 := by
    have ht : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
    have hpos : 0 < (p : ℝ) := by linarith
    dsimp [g]
    constructor
    · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr ht)]
    · apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
      nlinarith [sq_nonneg ((p : ℝ) - 1)]
  have hsum : (∑ p ∈ S, 1 / (p : ℝ)) / 2 ≤ ∑ p ∈ S, g p := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun p hp => (hloc p hp).1
  refine ⟨S, hS, ?_⟩
  calc
    (∏ p ∈ S, (1 - g p)) ≤ ∏ p ∈ S, Real.exp (-g p) :=
      Finset.prod_le_prod (fun p hp => sub_nonneg.mpr (hloc p hp).2)
        (fun p _ => by linarith [Real.add_one_le_exp (-g p)])
    _ = Real.exp (-(∑ p ∈ S, g p)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

end Fleet661


namespace Fleet661

open Filter Asymptotics

theorem squareSieveMask_card_le_real_product (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ((squareSieveMask P).card : ℝ) ≤
      (∏ p ∈ P, (1-((p:ℝ)-1)/(p:ℝ)^2)) * (squareSievePeriod P : ℝ) := by
  have hc := squareSieveMask_card_le P hP
  calc
    _ ≤ ((∏ p ∈ P, (p^2-p+1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ∏ p ∈ P, (((p^2-p+1 : ℕ) : ℝ)) := by simp only [Nat.cast_prod]
    _ = ∏ p ∈ P, ((1-((p:ℝ)-1)/(p:ℝ)^2)*(p:ℝ)^2) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hle : p ≤ p^2 := by
        simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left p (hP p hp).one_le
      have hne : (p:ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
      rw [Nat.cast_add,Nat.cast_sub hle,Nat.cast_pow,Nat.cast_one]
      field_simp
      ring
    _ = _ := by simp only [Finset.prod_mul_distrib,squareSievePeriod,Nat.cast_prod,Nat.cast_pow]

theorem exists_arbitrarily_sparse_sum_two_squares_cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q : ℕ) (R : Finset ℕ), 0 < Q ∧ (R.card : ℝ) ≤ δ*(Q:ℝ) ∧
      ∀ t : ℕ, (∃ x y : ℕ, t = x^2+y^2) → t%Q ∈ R := by
  obtain ⟨P,hP,hsmall⟩ := exists_prime_three_mod_four_sieve_product_lt hδ
  have hpr : ∀ p ∈ P, Nat.Prime p := fun p hp => (hP p hp).1
  refine ⟨squareSievePeriod P, squareSieveMask P, squareSievePeriod_pos hpr, ?_,
    fun _ ht => mod_mem_squareSieveMask hP ht⟩
  exact (squareSieveMask_card_le_real_product P hpr).trans
    (mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg _))

/-- A direct periodic-sieve proof that the canonical balanced minimum grows
sublinearly. The Erdős 661 question compares it to n / sqrt(log n). -/
theorem minimalCrossDistances_isLittleO_linear :
    (fun n : ℕ => (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ))
        =o[atTop] (fun n : ℕ => (n : ℝ)) :=
  minimalCrossDistances_isLittleO_linear_of_residue_covers
    (fun _ hδ => exists_arbitrarily_sparse_sum_two_squares_cover hδ)

end Fleet661

namespace Fleet661

/-- The residue pairs whose sum of two squares is zero in a finite ring. -/
noncomputable def normZeroResidues (R : Type*) [CommRing R] [Fintype R] :
    Finset (R × R) := by
  classical
  exact Finset.univ.filter fun z : R × R => z.1 ^ 2 + z.2 ^ 2 = 0

@[simp] lemma mem_normZeroResidues {R : Type*} [CommRing R] [Fintype R] {z : R × R} :
    z ∈ normZeroResidues R ↔ z.1 ^ 2 + z.2 ^ 2 = 0 := by
  classical
  simp [normZeroResidues]

lemma natCast_mem_normZeroResidues_iff (m : ℕ) [NeZero m] (x y : ℕ) :
    ((x : ZMod m), (y : ZMod m)) ∈ normZeroResidues (ZMod m) ↔ m ∣ x ^ 2 + y ^ 2 := by
  rw [mem_normZeroResidues]
  change ((x : ZMod m)^2 + (y : ZMod m)^2 = 0) ↔ m ∣ x^2 + y^2
  calc
    _ ↔ (Nat.castRingHom (ZMod m) (x^2 + y^2) = 0) := by
      (simp only [map_add, map_pow]; rfl)
    _ ↔ _ := CharP.cast_eq_zero_iff (ZMod m) m (x^2 + y^2)

/-- At a split prime the two isotropic lines meet only at the origin. -/
theorem split_prime_normZeroResidues_card {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (normZeroResidues (ZMod p)).card = 2 * p - 1 := by
  classical
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    norm_num at hp4
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega : p % 4 ≠ 3)
  have hr2 : r ^ 2 = -1 := by
    rw [pow_two]
    exact hr.symm
  let V : Finset (ZMod p × ZMod p) :=
    ({0} : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
  let H : Finset (ZMod p × ZMod p) :=
    ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ ({0} : Finset (ZMod p))
  have hVH : Disjoint V H := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x, y⟩ hx hy
    have hx0 : x = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    have hxne : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hy).1).1
    exact hxne hx0
  have haxes (w : ZMod p × ZMod p) : w ∈ V ∪ H ↔ w.1 * w.2 = 0 := by
    rcases w with ⟨x, y⟩
    change (x, y) ∈ V ∪ H ↔ x * y = 0
    simp only [V, H, Finset.mem_union, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, Finset.mem_singleton, and_true, mul_eq_zero]
    tauto
  have hprod (a : ZMod p × ZMod p) :
      (splitCoordinates r a).1 * (splitCoordinates r a).2 = a.1 ^ 2 + a.2 ^ 2 := by
    simpa [splitCoordinates] using (splitCoordinates_cross_product r hr2 a (0, 0))
  have hi := splitCoordinates_injective hp2 r hr2
  have hs := Finite.surjective_of_injective hi
  have he : (normZeroResidues (ZMod p)).image (splitCoordinates r) = V ∪ H := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      exact (haxes _).mpr ((hprod a).trans (mem_normZeroResidues.mp ha))
    · intro hw
      obtain ⟨a, rfl⟩ := hs w
      exact Finset.mem_image.mpr ⟨a, mem_normZeroResidues.mpr
        ((hprod a).symm.trans ((haxes _).mp hw)), rfl⟩
  have hV : V.card = p := by simp [V, ZMod.card]
  have hH : H.card = p - 1 := by
    simp [H, Finset.card_erase_of_mem, ZMod.card]
  calc
    (normZeroResidues (ZMod p)).card =
        ((normZeroResidues (ZMod p)).image (splitCoordinates r)).card :=
      (Finset.card_image_of_injective _ hi).symm
    _ = 2 * p - 1 := by
      rw [he, Finset.card_union_of_disjoint hVH, hV, hH]
      have hp : Nat.Prime p := Fact.out
      have hp0 := hp.pos
      omega

end Fleet661

namespace Fleet661

lemma normZeroResidues_card_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] (e : R ≃+* S) :
    (normZeroResidues R).card = (normZeroResidues S).card := by
  classical
  refine Finset.card_bij (fun z _ => (e z.1, e z.2)) ?_ ?_ ?_
  · intro z hz
    apply mem_normZeroResidues.mpr
    simpa only [map_add, map_pow, map_zero] using congrArg (e : R → S) (mem_normZeroResidues.mp hz)
  · intro a ha b hb he
    apply Prod.ext
    · exact e.injective (congrArg (Prod.fst : S × S → S) he)
    · exact e.injective (congrArg (Prod.snd : S × S → S) he)
  · intro z hz
    refine ⟨(e.symm z.1, e.symm z.2), mem_normZeroResidues.mpr ?_, ?_⟩
    · simpa only [map_add, map_pow, map_zero] using
        congrArg (e.symm : S → R) (mem_normZeroResidues.mp hz)
    · exact Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)

lemma normZeroResidues_card_prod (R S : Type*) [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] :
    (normZeroResidues (R × S)).card = (normZeroResidues R).card * (normZeroResidues S).card := by
  classical
  let e := ringPointProductEquiv R S
  have hm (z : (R × S) × (R × S)) :
      z ∈ normZeroResidues (R × S) ↔ e z ∈ normZeroResidues R ×ˢ normZeroResidues S := by
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rw [Finset.mem_product]
    simp only [mem_normZeroResidues]
    change ((a ^ 2 + c ^ 2, b ^ 2 + d ^ 2) : R × S) = (0, 0) ↔
      a ^ 2 + c ^ 2 = 0 ∧ b ^ 2 + d ^ 2 = 0
    constructor
    · intro h
      exact ⟨congrArg (Prod.fst : R × S → R) h, congrArg (Prod.snd : R × S → S) h⟩
    · rintro ⟨hr, hs⟩
      exact Prod.ext hr hs
  rw [← Finset.card_product]
  refine Finset.card_bij (fun z _ => e z) (fun z hz => (hm z).mp hz) ?_ ?_
  · intro a ha b hb he
    exact e.injective he
  · intro z hz
    exact ⟨e.symm z, (hm _).mpr (by simpa only [e.apply_symm_apply] using hz),
      e.apply_symm_apply z⟩

theorem zmod_normZeroResidues_card_coprime (m n : ℕ) [NeZero m] [NeZero n]
    (hc : m.Coprime n) :
    (normZeroResidues (ZMod (m * n))).card =
      (normZeroResidues (ZMod m)).card * (normZeroResidues (ZMod n)).card :=
  (normZeroResidues_card_ringEquiv (ZMod.chineseRemainder hc)).trans
    (normZeroResidues_card_prod (ZMod m) (ZMod n))

lemma normZeroResidues_zmod_one_card : (normZeroResidues (ZMod 1)).card = 1 := by
  classical
  have hfull : normZeroResidues (ZMod 1) = Finset.univ := by
    ext z
    simp only [mem_normZeroResidues, Finset.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [hfull, Finset.card_univ, Fintype.card_prod, ZMod.card, one_mul]

/-- Exact count of the lattice residue pairs of norm divisible by a product
of distinct split primes. -/
theorem splitPrimeProduct_normZeroResidues_card (P : Finset ℕ) (M : ℕ) [NeZero M]
    (hM : M = ∏ p ∈ P, p) (hP : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1) :
    (normZeroResidues (ZMod M)).card = ∏ p ∈ P, (2 * p - 1) := by
  classical
  have result (S : Finset ℕ) : ∀ (m : ℕ) [NeZero m], m = (∏ p ∈ S, p) →
      (∀ p ∈ S, Nat.Prime p ∧ p % 4 = 1) →
      (normZeroResidues (ZMod m)).card = ∏ p ∈ S, (2 * p - 1) := by
    induction S using Finset.induction_on with
    | empty =>
      intro m _ hm _
      have hm1 : m = 1 := by simpa only [Finset.prod_empty] using hm
      rw [Finset.prod_empty]
      exact (normZeroResidues_card_ringEquiv (ZMod.ringEquivCongr hm1)).trans
        normZeroResidues_zmod_one_card
    | @insert p S hps ih =>
      intro m _ hm hall
      let d : ℕ := ∏ q ∈ S, q
      have hp := hall p (Finset.mem_insert_self p S)
      have hS : ∀ q ∈ S, Nat.Prime q ∧ q % 4 = 1 :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have hd : 0 < d := Finset.prod_pos fun q hq => (hS q hq).1.pos
      let : NeZero d := ⟨hd.ne'⟩
      let : Fact p.Prime := ⟨hp.1⟩
      have hmd : m = p * d := by simpa only [Finset.prod_insert hps, d] using hm
      have hcop : p.Coprime d := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        apply (Nat.coprime_primes hp.1 (hS q hq).1).mpr
        intro he
        subst q
        exact hps hq
      calc
        (normZeroResidues (ZMod m)).card = (normZeroResidues (ZMod (p * d))).card :=
          normZeroResidues_card_ringEquiv (ZMod.ringEquivCongr hmd)
        _ = (normZeroResidues (ZMod p)).card * (normZeroResidues (ZMod d)).card :=
          zmod_normZeroResidues_card_coprime p d hcop
        _ = ∏ q ∈ insert p S, (2 * q - 1) := by
          rw [split_prime_normZeroResidues_card hp.2, ih d rfl hS, Finset.prod_insert hps]
  exact result P M hM hP

end Fleet661

namespace Fleet661

open scoped BigOperators

theorem exists_prime_one_mod_four_finset_card (k : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧ S.card = k := by
  have hinf := Nat.infinite_setOfPred_prime_and_modEq
    (q := 4) (a := 1) (by decide) (by decide)
  obtain ⟨S, hS, hk⟩ := hinf.exists_subset_card_eq k
  exact ⟨S, fun _ hp => hS hp, hk⟩

theorem exists_prime_one_mod_four_split_product_gt (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧
      C < ∏ p ∈ S, (2 - 1 / (p : ℝ)) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 3 / 2 by norm_num)
  obtain ⟨S, hS, hcard⟩ := exists_prime_one_mod_four_finset_card k
  refine ⟨S, hS, hk.trans_le ?_⟩
  calc
    (3 / 2 : ℝ) ^ k = ∏ _p ∈ S, (3 / 2 : ℝ) := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ p ∈ S, (2 - 1 / (p : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => by norm_num)
      intro p hp
      have htwo : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
      have hpos : 0 < (p : ℝ) := by linarith
      have hfrac : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hpos).mpr (by linarith)
      linarith

end Fleet661

namespace Fleet661

open scoped BigOperators

theorem splitPrimeProduct_squarefree (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) : Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
  · intro p hp
    exact (hP p hp).1.prime.squarefree

theorem splitPrimeProduct_eq_sq_add_sq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) :
    ∃ a b : ℕ, (∏ p ∈ P, p) = a^2 + b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hthree
  rw [Nat.primeFactors_prod (fun p hp => (hP p hp).1)] at hp
  have hone := (hP p hp).2
  omega

theorem splitPrimeProduct_ratio_eq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) :
    ((∏ p ∈ P, (2 * p - 1) : ℕ) : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) =
      ∏ p ∈ P, (2 - 1 / (p : ℝ)) := by
  simp only [Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpos := (hP p hp).1.pos
  have hsub : 1 ≤ 2 * p := by omega
  have hne : (p : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp

theorem exists_split_squarefree_normZeroResidues_ratio_gt (C : ℝ) :
    ∃ M : ℕ+, Squarefree (M : ℕ) ∧
      (∀ p ∈ (M : ℕ).primeFactors, p % 4 = 1) ∧
      (∃ a b : ℕ, (M : ℕ) = a^2 + b^2) ∧
      C < (((normZeroResidues (ZMod (M : ℕ))).card - 1 : ℕ) : ℝ) / ((M : ℕ) : ℝ) := by
  classical
  obtain ⟨P, hP, hlarge⟩ := exists_prime_one_mod_four_split_product_gt (C + 1)
  let M : ℕ := ∏ p ∈ P, p
  let N : ℕ := ∏ p ∈ P, (2 * p - 1)
  have hM : 0 < M := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hN : 0 < N := by
    apply Finset.prod_pos
    intro p hp
    have := (hP p hp).1.pos
    omega
  let M' : ℕ+ := ⟨M, hM⟩
  let : NeZero M := ⟨hM.ne'⟩
  refine ⟨M', splitPrimeProduct_squarefree P hP, ?_, splitPrimeProduct_eq_sq_add_sq P hP, ?_⟩
  · intro p hp
    change p ∈ (∏ q ∈ P, q).primeFactors at hp
    rw [Nat.primeFactors_prod (fun q hq => (hP q hq).1)] at hp
    exact (hP p hp).2
  · change C < (((normZeroResidues (ZMod M)).card - 1 : ℕ) : ℝ) / (M : ℝ)
    have hcard : (normZeroResidues (ZMod M)).card = N :=
      splitPrimeProduct_normZeroResidues_card P M rfl hP
    have hr : (N : ℝ) / (M : ℝ) = ∏ p ∈ P, (2 - 1 / (p : ℝ)) :=
      splitPrimeProduct_ratio_eq P hP
    have hmpos : 0 < (M : ℝ) := by exact_mod_cast hM
    have hmone : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
    have hdebit : 1 / (M : ℝ) ≤ 1 := (div_le_iff₀ hmpos).mpr (by simpa using hmone)
    rw [hcard, Nat.cast_sub (show 1 ≤ N from hN), Nat.cast_one, sub_div]
    linarith

end Fleet661

namespace Fleet661

/-- An integer coordinate in a translated copy of the standard residue box. -/
def residueTileCoord (M u : ℕ) (r : ZMod M) : ℤ :=
  (M : ℤ) * (u : ℤ) + (r.val : ℤ)

lemma residueTileCoord_cast (M u : ℕ) [NeZero M] (r : ZMod M) :
    ((residueTileCoord M u r : ℤ) : ZMod M) = r := by
  simp only [residueTileCoord, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]

lemma residueTileCoord_eq_iff (M : ℕ) [NeZero M] {u v : ℕ} {r s : ZMod M} :
    residueTileCoord M u r = residueTileCoord M v s ↔ u = v ∧ r = s := by
  constructor
  · intro h
    have hrs : r = s := by
      simpa only [residueTileCoord_cast] using congrArg (fun z : ℤ => (z : ZMod M)) h
    subst s
    have hmul : (M : ℤ) * (u : ℤ) = (M : ℤ) * (v : ℤ) := add_right_cancel h
    have hM : (M : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    have huv : (u : ℤ) = (v : ℤ) := mul_left_cancel₀ hM hmul
    exact ⟨by exact_mod_cast huv, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def residueTilePoint (M : ℕ) (z : (ZMod M × ZMod M) × (ℕ × ℕ)) : ℤ × ℤ :=
  (residueTileCoord M z.2.1 z.1.1, residueTileCoord M z.2.2 z.1.2)

lemma residueTilePoint_injective (M : ℕ) [NeZero M] :
    Function.Injective (residueTilePoint M) := by
  rintro ⟨⟨r,s⟩,u,v⟩ ⟨⟨r',s'⟩,u',v'⟩ he
  have h1 := (residueTileCoord_eq_iff M).mp
    (show residueTileCoord M u r = residueTileCoord M u' r' from congrArg Prod.fst he)
  have h2 := (residueTileCoord_eq_iff M).mp
    (show residueTileCoord M v s = residueTileCoord M v' s' from congrArg Prod.snd he)
  exact Prod.ext (Prod.ext h1.2 h2.2) (Prod.ext h1.1 h2.1)

def residueTileSet (M T : ℕ) (S : Finset (ZMod M × ZMod M)) : Finset (ℤ × ℤ) :=
  (S ×ˢ ((Finset.range T) ×ˢ (Finset.range T))).image (residueTilePoint M)

theorem residueTileSet_card (M T : ℕ) [NeZero M] (S : Finset (ZMod M × ZMod M)) :
    (residueTileSet M T S).card = S.card * T ^ 2 := by
  rw [residueTileSet, Finset.card_image_of_injective _ (residueTilePoint_injective M)]
  simp only [Finset.card_product, Finset.card_range, pow_two]

lemma residueTileSet_mem_residue {M T : ℕ} [NeZero M] {S : Finset (ZMod M × ZMod M)}
    {z : ℤ × ℤ} (hz : z ∈ residueTileSet M T S) :
    ((z.1 : ZMod M), (z.2 : ZMod M)) ∈ S := by
  obtain ⟨⟨⟨r,s⟩,u,v⟩, h, rfl⟩ := Finset.mem_image.mp hz
  simpa only [residueTilePoint, residueTileCoord_cast] using (Finset.mem_product.mp h).1

lemma residueTileCoord_bounds (M T u : ℕ) [NeZero M] (r : ZMod M) (hu : u < T) :
    0 ≤ residueTileCoord M u r ∧ residueTileCoord M u r ≤ (M : ℤ) * T := by
  have hr : (r.val : ℤ) < (M : ℤ) := by exact_mod_cast r.val_lt
  have hu' : (u : ℤ) + 1 ≤ (T : ℤ) := by exact_mod_cast (Nat.succ_le_of_lt hu)
  have hm := mul_le_mul_of_nonneg_left hu' (show (0 : ℤ) ≤ (M : ℤ) by positivity)
  unfold residueTileCoord
  constructor
  · positivity
  · nlinarith

lemma residueTileSet_bounds {M T : ℕ} [NeZero M] {S : Finset (ZMod M × ZMod M)}
    {z : ℤ × ℤ} (hz : z ∈ residueTileSet M T S) :
    (0 ≤ z.1 ∧ z.1 ≤ (M : ℤ) * T) ∧ (0 ≤ z.2 ∧ z.2 ≤ (M : ℤ) * T) := by
  obtain ⟨⟨⟨r,s⟩,u,v⟩, h, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_product.mp h).2
  exact ⟨residueTileCoord_bounds M T u r (Finset.mem_range.mp hu),
    residueTileCoord_bounds M T v s (Finset.mem_range.mp hv)⟩

lemma residueTileSet_squaredDelta_le {M T : ℕ} [NeZero M]
    {S U : Finset (ZMod M × ZMod M)} {a b : ℤ × ℤ}
    (ha : a ∈ residueTileSet M T S) (hb : b ∈ residueTileSet M T U) :
    integerSquaredDelta a b ≤ (M : ℤ) * ((2 * M * T^2 : ℕ) : ℤ) := by
  obtain ⟨ha1, ha2⟩ := residueTileSet_bounds ha
  obtain ⟨hb1, hb2⟩ := residueTileSet_bounds hb
  have hsq {x y L : ℤ} (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L) :
      (x - y)^2 ≤ L^2 := by
    have hprod := mul_nonneg (show 0 ≤ L - (x - y) by omega)
      (show 0 ≤ L + (x - y) by omega)
    nlinarith
  calc
    integerSquaredDelta a b ≤ ((M : ℤ) * T)^2 + ((M : ℤ) * T)^2 :=
      add_le_add (hsq ha1 hb1) (hsq ha2 hb2)
    _ = (M : ℤ) * ((2 * M * T^2 : ℕ) : ℤ) := by push_cast; ring

/-- Any set of nonzero isotropic residues gives a full mask of tiles opposite
the zero class, with exact Euclidean cardinalities and a represented quotient palette. -/
theorem exists_residueTile_plane_colors (M T : ℕ) [NeZero M]
    (S : Finset (ZMod M × ZMod M))
    (hzero : (0, 0) ∉ S) (hnorm : ∀ r ∈ S, r.1^2 + r.2^2 = 0)
    (hRepM : ∃ x y : ℕ, M = x^2 + y^2) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = S.card * T^2 ∧ B.card = T^2 ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (2 * M * T^2)).card := by
  classical
  let U : Finset (ZMod M × ZMod M) := {(0,0)}
  let A := residueTileSet M T S
  let B := residueTileSet M T U
  have hzB (b : ℤ × ℤ) (hb : b ∈ B) : ((b.1 : ZMod M), (b.2 : ZMod M)) = (0,0) :=
    Finset.mem_singleton.mp (residueTileSet_mem_residue hb)
  have hd : Disjoint (A.image integerPlanePoint) (B.image integerPlanePoint) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hz'
    have hba := integerPlanePoint_injective heq
    subst b
    have hra := residueTileSet_mem_residue ha
    rw [hzB a hb] at hra
    exact hzero hra
  refine ⟨A.image integerPlanePoint, B.image integerPlanePoint, ?_, ?_, hd, ?_⟩
  · rw [Finset.card_image_of_injective _ integerPlanePoint_injective]
    exact residueTileSet_card M T S
  · rw [Finset.card_image_of_injective _ integerPlanePoint_injective]
    simpa [B, U] using residueTileSet_card M T U
  · apply integer_crossDistanceSet_card_le_represented_quotients A B M _
      (Nat.pos_of_ne_zero (NeZero.ne M)) hRepM
    · intro a ha
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [Int.cast_add, Int.cast_pow] using hnorm _ (residueTileSet_mem_residue ha)
    · intro b hb
      have h := hzB b hb
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.fst h),
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.snd h)⟩
    · intro a ha b hb
      exact residueTileSet_squaredDelta_le ha hb

/-- All nonzero isotropic residues versus the zero residue. -/
theorem exists_unequal_normZero_plane_colors (M T : ℕ) [NeZero M]
    (hRepM : ∃ x y : ℕ, M = x^2 + y^2) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = ((normZeroResidues (ZMod M)).card - 1) * T^2 ∧
      B.card = T^2 ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (2 * M * T^2)).card := by
  classical
  let S := (normZeroResidues (ZMod M)).erase (0,0)
  have hmem : ((0,0) : ZMod M × ZMod M) ∈ normZeroResidues (ZMod M) := by
    simp [mem_normZeroResidues]
  have hc : S.card = (normZeroResidues (ZMod M)).card - 1 :=
    Finset.card_erase_of_mem hmem
  obtain ⟨A, B, ha, hb, hd, hk⟩ := exists_residueTile_plane_colors M T S
    (Finset.notMem_erase _ _) (fun r hr => mem_normZeroResidues.mp (Finset.mem_of_mem_erase hr))
    hRepM
  exact ⟨A, B, ha.trans (congrArg (fun n : ℕ => n * T^2) hc), hb, hd, hk⟩

end Fleet661

namespace Fleet661

lemma splitPrimeProduct_sum_two_squares (P : Finset ℕ)
    (hall : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1) :
    ∃ x y : ℕ, (∏ p ∈ P, p) = x^2 + y^2 := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert p S hps ih =>
    have hp := hall p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, Nat.Prime q ∧ q % 4 = 1 :=
      fun q hq => hall q (Finset.mem_insert_of_mem hq)
    let : Fact p.Prime := ⟨hp.1⟩
    have hp4 := hp.2
    obtain ⟨u,v,huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3)
    obtain ⟨x,y,hxy⟩ := ih hS
    rw [Finset.prod_insert hps]
    exact Nat.sq_add_sq_mul huv.symm hxy

/-- Complete tile colors for a squarefree product of split rational primes. -/
theorem exists_splitPrimeProduct_plane_colors (P : Finset ℕ) (M T : ℕ) [NeZero M]
    (hM : M = ∏ p ∈ P, p) (hP : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = ((∏ p ∈ P, (2*p - 1)) - 1) * T^2 ∧ B.card = T^2 ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (2*M*T^2)).card := by
  have hrep : ∃ x y : ℕ, M = x^2 + y^2 := by
    rw [hM]
    exact splitPrimeProduct_sum_two_squares P hP
  obtain ⟨A,B,ha,hb,hd,hk⟩ := exists_unequal_normZero_plane_colors M T hrep
  rw [splitPrimeProduct_normZeroResidues_card P M hM hP] at ha
  exact ⟨A,B,ha,hb,hd,hk⟩

end Fleet661

namespace Fleet661

/-- The four finite construction estimates imply the rescaled analytic bound. -/
theorem unequal_palette_interpolation_real
    {C ε H M n X lognRoot logXRoot : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hH : 0 < H)
    (hM : 0 ≤ M) (hn : 0 ≤ n) (hX : 0 ≤ X)
    (hlogn : 0 < lognRoot) (hlogX : 0 < logXRoot)
    (hlogs : lognRoot ≤ 2 * logXRoot)
    (hsize : H * X ≤ 8 * M * n)
    (hratio : 16 * (C + 1) * M ≤ ε * H) :
    C * (X / logXRoot) ≤ ε * (n / lognRoot) := by
  have hsize' := mul_le_mul_of_nonneg_left hsize
    (show 0 ≤ 2 * C by positivity)
  have hratio' := mul_le_mul_of_nonneg_right hratio hn
  have hCX : 2 * C * X ≤ ε * n := by
    by_contra! hbad
    have hstrict := mul_lt_mul_of_pos_left hbad hH
    have hMn := mul_nonneg hM hn
    have hεn := mul_nonneg hε.le hn
    nlinarith only [hsize', hratio', hstrict, hMn, hεn]
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ hlogX hlogn).mpr
  calc
    C * X * lognRoot ≤ C * X * (2 * logXRoot) :=
      mul_le_mul_of_nonneg_left hlogs (mul_nonneg hC hX)
    _ = (2 * C * X) * logXRoot := by ring
    _ ≤ (ε * n) * logXRoot := mul_le_mul_of_nonneg_right hCX hlogX.le

lemma unequal_palette_real_ratio_budget {C ε H M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hratio : 16 * (C + 1) / ε < H / M) :
    16 * (C + 1) * M ≤ ε * H := by
  have h := (div_lt_div_iff₀ hε hM).mp hratio
  simpa only [mul_comm H ε] using h.le

end Fleet661

namespace Fleet661

theorem interpolation_color_card_lower (H n T : ℕ) (hH : 1 ≤ H)
    (hT : T = (n / H).sqrt + 1) : n ≤ H * T^2 := by
  have hq : n / H < T^2 := by
    simpa only [hT, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n / H)
  have hb := (Nat.div_lt_iff_lt_mul (show 0 < H from hH)).mp hq
  simpa only [Nat.mul_comm] using hb.le

theorem interpolation_color_card_upper (H n T : ℕ) (hH : 1 ≤ H) (hHn : H^2 ≤ n)
    (hT : T = (n / H).sqrt + 1) : H * T^2 ≤ 4*n := by
  have hq : H ≤ n / H := (Nat.le_div_iff_mul_le (show 0 < H from hH)).mpr
    (by simpa only [pow_two] using hHn)
  have hs : 0 < (n / H).sqrt := Nat.sqrt_pos.mpr (by omega)
  have ht : T ≤ 2*(n / H).sqrt := by omega
  have hsquare := Nat.sqrt_le' (n / H)
  have hprod := Nat.mul_le_mul_left H hsquare
  have hdiv : H * (n / H) ≤ n := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self n H
  calc
    H*T^2 ≤ H*(2*(n/H).sqrt)^2 :=
      Nat.mul_le_mul_left H (Nat.pow_le_pow_left ht 2)
    _ = 4*(H*((n/H).sqrt)^2) := by ring
    _ ≤ 4*(H*(n/H)) := Nat.mul_le_mul_left 4 hprod
    _ ≤ 4*n := Nat.mul_le_mul_left 4 hdiv

theorem interpolation_count_threshold (H M n T X N₀ : ℕ)
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : H*N₀ ≤ n)
    (hT : T = (n / H).sqrt + 1) (hX : X = 2*M*T^2) : N₀ ≤ X := by
  have hq : N₀ ≤ n/H := (Nat.le_div_iff_mul_le (show 0 < H from hH)).mpr
    (by simpa only [Nat.mul_comm] using hN)
  have hs : n/H < T^2 := by
    simpa only [hT, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n/H)
  have hx : T^2 ≤ X := by
    simpa only [hX, one_mul] using
      Nat.mul_le_mul_right (T^2) (show 1 ≤ 2*M by omega)
  exact hq.trans (hs.le.trans hx)

theorem interpolation_n_le_X_sq (H M n T X : ℕ)
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hHn : H^2 ≤ n)
    (hT : T = (n / H).sqrt + 1) (hX : X = 2*M*T^2) : n ≤ X^2 := by
  have hHsq : H ≤ n/H := (Nat.le_div_iff_mul_le (show 0 < H from hH)).mpr
    (by simpa only [pow_two] using hHn)
  have hq : n/H < T^2 := by
    simpa only [hT, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n/H)
  have hx : T^2 ≤ X := by
    simpa only [hX, one_mul] using
      Nat.mul_le_mul_right (T^2) (show 1 ≤ 2*M by omega)
  calc
    n ≤ H*T^2 := interpolation_color_card_lower H n T hH hT
    _ ≤ (T^2)*(T^2) := Nat.mul_le_mul_right _ (hHsq.trans hq.le)
    _ ≤ X^2 := by simpa only [pow_two] using Nat.mul_le_mul hx hx

theorem sqrt_log_le_two_mul_sqrt_log_of_le_sq (n X : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X^2) :
    Real.sqrt (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
  have hX : 1 ≤ X := by
    by_contra! hz
    have : X = 0 := by omega
    simp [this] at hnX
    omega
  have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnXreal : (n : ℝ) ≤ (X : ℝ)^2 := by exact_mod_cast hnX
  have hlog := Real.log_le_log hnreal hnXreal
  rw [Real.log_pow] at hlog
  have hnon : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXreal
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    Real.log (n : ℝ) ≤ 2 * Real.log (X : ℝ) := by simpa only [Nat.cast_ofNat] using hlog
    _ ≤ 4 * Real.log (X : ℝ) := by linarith only [hnon]
    _ = (2 * Real.sqrt (Real.log (X : ℝ)))^2 := by norm_num [mul_pow, Real.sq_sqrt hnon]

end Fleet661

namespace Fleet661

/-- Thin two disjoint plane configurations independently to exact cardinalities. -/
theorem exists_plane_colors_of_card_le
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} {n m : ℕ} {z : ℝ}
    (hA : n ≤ A.card) (hB : m ≤ B.card) (hAB : Disjoint A B)
    (hz : ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ z) :
    ∃ U V : Finset (EuclideanSpace ℝ (Fin 2)),
      U.card = n ∧ V.card = m ∧ Disjoint U V ∧
      ((Erdos661.crossDistanceSet U V).card : ℝ) ≤ z := by
  classical
  obtain ⟨U, hUA, hU⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨V, hVB, hV⟩ := Finset.exists_subset_card_eq hB
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun _ hu hv =>
    Finset.disjoint_left.mp hAB (hUA hu) (hVB hv)
  have hc : (Erdos661.crossDistanceSet U V).card ≤ (Erdos661.crossDistanceSet A B).card :=
    Finset.card_le_card (crossDistanceSet_mono hUA hVB)
  exact ⟨U,V,hU,hV,hUV,(show ((Erdos661.crossDistanceSet U V).card : ℝ) ≤
    ((Erdos661.crossDistanceSet A B).card : ℝ) by exact_mod_cast hc).trans hz⟩

open Filter in
/-- A fixed admissible divisor for each accuracy suffices for every prescribed
divisor tending to infinity, with the same bound on actual cross distances. -/
theorem exists_plane_colors_variable_imbalance
    (scale : ℕ → ℝ) (h : ℕ → ℕ) (hlim : Tendsto h atTop atTop)
    (hfixed : ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n ∧ B.card = n / H ∧ Disjoint A B ∧
        ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ ε * scale n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n ∧ B.card = n / h n ∧ Disjoint A B ∧
        ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ ε * scale n := by
  intro ε hε
  obtain ⟨H, hH, hgood⟩ := hfixed ε hε
  have hlarge : ∀ᶠ n : ℕ in atTop, H ≤ h n := (tendsto_atTop.mp hlim) H
  filter_upwards [hgood, hlarge] with n hn hh
  obtain ⟨A,B,ha,hb,hd,hk⟩ := hn
  exact exists_plane_colors_of_card_le ha.ge
    ((Nat.div_le_div_left hh hH).trans hb.ge) hd hk

end Fleet661

/-
Analytic estimates adapted from lefttosolve2/open-math-agents, credited to @JaviSoto.
Upstream commit 108b117b9cbc88fc4c76dbcf7fcb56b7370989c3, source file
proofs/Erdos661.erdos_661.variants.grid_upper_bound.lean, blob e3643a3841e3d1fffa952c48cdda28d0eda72ade.
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
Changes for this module: retained the analytic count, exposed count_asymptotic, and
omitted the grid geometry and submission wrapper. License and notice accompany the worker packet.
-/
namespace OMA.Grid89

open Filter
open scoped BigOperators

/-- The reciprocal sum over numbers whose inert prime exponents are even. The term at zero
is zero by the convention for the reciprocal in ℝ. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (∑ m ∈ ((Finset.range (N + 1)).filter fun m =>
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)), (m : ℝ)⁻¹) ≤
      C * Real.sqrt (Real.log N)

/-- Chebyshev's weighted counting estimate on the same multiplicative set. -/
def H2 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    let S := ((Finset.range (N + 1)).filter fun m =>
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m))
    (∑ m ∈ S, Real.log m) ≤ D * N * ∑ m ∈ S, (m : ℝ)⁻¹

open Asymptotics

/-- Separate the integers at √N. Above the cutoff each term contributes at least log(N)/2. -/
private lemma count_from_log_sum (S : Finset ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (S.card : ℝ) ≤ (Nat.sqrt N + 1 : ℕ) +
      2 * (∑ m ∈ S, Real.log m) / Real.log N := by
  let small := S.filter fun m => m ≤ Nat.sqrt N
  let large := S.filter fun m => ¬ m ≤ Nat.sqrt N
  have hsplit : small.card + large.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hs : small.card ≤ Nat.sqrt N + 1 := by
    rw [← Finset.card_range (Nat.sqrt N + 1)]
    apply Finset.card_le_card
    intro m hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2)
  have hl : (large.card : ℝ) * Real.log N ≤ 2 * ∑ m ∈ S, Real.log m := calc
    _ = ∑ _m ∈ large, Real.log N := by simp
    _ ≤ ∑ m ∈ large, 2 * Real.log m := by
      apply Finset.sum_le_sum
      intro m hm
      have hsq := Nat.sqrt_lt.mp (lt_of_not_ge (Finset.mem_filter.mp hm).2)
      have hreal : (N : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast (show N ≤ m ^ 2 by simpa [sq] using hsq.le)
      have hnpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hnpos hreal
    _ = 2 * ∑ m ∈ large, Real.log m := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
        Real.log_natCast_nonneg i
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hl' := (le_div_iff₀ hlog).mpr hl
  rw [← hsplit, Nat.cast_add]
  exact add_le_add (by exact_mod_cast hs) hl'

/-- The two estimates for the multiplicative set imply the required counting bound. -/
theorem count_asymptotic (harmonic : H1) (weighted : H2) :
    (fun N : ℕ => (((Finset.range (N + 1)).filter fun m =>
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)).card : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (Real.log N).sqrt) := by
  obtain ⟨C, hC, hh⟩ := harmonic
  obtain ⟨D, hD, hw⟩ := weighted
  refine Asymptotics.isBigO_iff.mpr ⟨2 + 2 * D * C, ?_⟩
  filter_upwards [hh, hw, eventually_ge_atTop 2] with N hH hW hN
  let S := ((Finset.range (N + 1)).filter fun m =>
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m))
  change (∑ m ∈ S, Real.log m) ≤ D * N * ∑ m ∈ S, (m : ℝ)⁻¹ at hW
  change (∑ m ∈ S, (m : ℝ)⁻¹) ≤ C * (Real.log N).sqrt at hH
  have hn : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hn' : (0 : ℝ) ≤ N := by positivity
  have hlog := Real.log_pos hn
  have hroot := Real.sqrt_pos.2 hlog
  have hroot2 := Real.sq_sqrt hlog.le
  have hW' : (∑ m ∈ S, Real.log m) ≤ (D * N) * (C * (Real.log N).sqrt) :=
    hW.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have hsmall : ((Nat.sqrt N + 1 : ℕ) : ℝ) * (Real.log N).sqrt ≤ 2 * N := by
    have hlogN : (Real.log N).sqrt ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (Real.log_le_self hn')
    have hOne : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hn.le
    calc
      _ ≤ (Real.sqrt N + Real.sqrt N) * Real.sqrt N := by
        push_cast
        exact mul_le_mul (add_le_add Real.nat_sqrt_le_real_sqrt hOne) hlogN
          hroot.le (by positivity)
      _ = _ := by nlinarith [Real.sq_sqrt hn']
  have hlarge : (2 * (∑ m ∈ S, Real.log m) / Real.log N) * (Real.log N).sqrt
        ≤ 2 * D * C * N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog]
    calc
      _ ≤ (2 * ((D * N) * (C * (Real.log N).sqrt))) * (Real.log N).sqrt := by gcongr
      _ = _ := by linear_combination 2 * D * C * (N : ℝ) * hroot2
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (div_nonneg hn' hroot.le)]
  rw [← mul_div_assoc, le_div_iff₀ hroot]
  calc
    (S.card : ℝ) * _ ≤ _ :=
      mul_le_mul_of_nonneg_right (count_from_log_sum S hN) hroot.le
    _ ≤ _ := by rw [add_mul]; linarith

end OMA.Grid89

/- Rankin's bound for harmonic sums of integers selected by an arithmetic condition. -/

open Filter
open scoped Topology BigOperators

namespace Grid604Harmonic

noncomputable def series (S : ℕ → Prop) [DecidablePred S] (s : ℝ) : ℝ :=
  ∑' m : ℕ, if S m then 1 / (m : ℝ) ^ s else 0

lemma rankin (S : ℕ → Prop) [DecidablePred S] (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ ((Finset.range (N + 1)).filter S), (m : ℝ)⁻¹ ≤
      Real.exp 1 * series S (1 + 1 / Real.log N) := by
  let t := 1 / Real.log N
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos hn
  have ht : 0 < t := one_div_pos.mpr hlog
  let f (m : ℕ) := if S m then 1 / (m : ℝ) ^ (1 + t) else 0
  have hf (m : ℕ) : 0 ≤ f m := by dsimp [f]; split <;> positivity
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le hf _ (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+t))
    intro m
    dsimp [f]
    split <;> first | exact le_rfl | positivity
  calc
    _ ≤ ∑ m ∈ ((Finset.range (N + 1)).filter S), Real.exp 1 * f m := by
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.mem_filter] at hm
      dsimp only [f]
      rw [if_pos hm.2]
      by_cases hm0 : m = 0
      · subst m
        simp [Real.zero_rpow (by linarith : 1 + t ≠ 0)]
      have hmp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hmN : (m : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1))
      have hpow : (m : ℝ) ^ t ≤ Real.exp 1 := by
        rw [Real.rpow_def_of_pos hmp, Real.exp_le_exp]
        dsimp [t]
        rw [mul_one_div, div_le_iff₀ hlog, one_mul]
        exact Real.log_le_log hmp hmN
      rw [Real.rpow_add hmp, Real.rpow_one, ← mul_div_assoc, mul_one,
        le_div_iff₀ (mul_pos hmp (Real.rpow_pos_of_pos hmp _))]
      simpa [← mul_assoc, hmp.ne'] using hpow
    _ = Real.exp 1 * ∑ m ∈ ((Finset.range (N + 1)).filter S), f m := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun i _ => hf i) (Real.exp_pos _).le

lemma harmonicOfEulerComparison (S : ℕ → Prop) [DecidablePred S]
    {K : ℝ} (hK : 0 < K)
    (hEuler : ∀ᶠ s : ℝ in 𝓝[>] 1,
      series S s ^ 2 ≤ K * ∑' m : ℕ, 1 / (m : ℝ) ^ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ ((Finset.range (N + 1)).filter S), (m : ℝ)⁻¹ ≤ C * Real.sqrt (Real.log N) := by
  let s (N : ℕ) : ℝ := 1 + 1 / Real.log N
  have hl : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto s atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [s, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hl)
    · filter_upwards [hl.eventually_gt_atTop 0] with N hN
      exact lt_add_of_pos_right _ (one_div_pos.mpr hN)
  have hz := tendsto_sub_mul_tsum_nat_rpow.eventually_lt_const (show (1:ℝ) < 2 by norm_num)
  refine ⟨Real.exp 1 * Real.sqrt (2*K), by positivity, ?_⟩
  filter_upwards [hs.eventually hEuler, hs.eventually hz, eventually_ge_atTop 2] with N he hzN hn
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hz' : (∑' m : ℕ, 1 / (m : ℝ) ^ s N) ≤ 2 * Real.log N := by
    change (s N - 1) * (∑' m : ℕ, 1 / (m : ℝ) ^ s N) < 2 at hzN
    dsimp only [s] at hzN ⊢
    rw [add_sub_cancel_left, one_div, inv_mul_eq_div] at hzN
    simpa only [one_div] using ((div_lt_iff₀ hlog).mp hzN).le
  have hsq := he.trans (mul_le_mul_of_nonneg_left hz' hK.le)
  have hroot : series S (s N) ≤ Real.sqrt (2*K) * Real.sqrt (Real.log N) := by
    nlinarith [sq_nonneg (series S (s N) - Real.sqrt (2*K) * Real.sqrt (Real.log N)),
      Real.sq_sqrt (show 0 ≤ 2*K by positivity), Real.sq_sqrt hlog.le,
      mul_nonneg (Real.sqrt_nonneg (2*K)) (Real.sqrt_nonneg (Real.log N)),
      mul_pow (Real.sqrt (2*K)) (Real.sqrt (Real.log N)) 2]
  simpa [mul_assoc] using (rankin S N hn).trans
    (mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le)


noncomputable def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have hv := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (-1)) h
  have hh : ZMod.χ₄ (-1) = -1 := by decide
  simp [chi4, MulChar.ringHomComp_apply, hh, MulChar.one_apply isUnit_one.neg] at hv
  norm_num at hv

lemma eventually_bounded_chi4 :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ‖chi4.LFunction (s : ℂ)‖ ≤ ‖chi4.LFunction 1‖ + 1 := by
  have hc : ContinuousAt (fun s : ℝ => ‖chi4.LFunction (s : ℂ)‖) 1 :=
    ((chi4.differentiable_LFunction chi4_ne_one).continuous.comp Complex.continuous_ofReal).norm.continuousAt
  have hh := hc.continuousWithinAt (s := Set.Ioi 1)
  apply (hh.tendsto.eventually_lt_const _).mono fun _ hs => hs.le
  simp

lemma correction_le_zeta_two {s : ℝ} (hs : 1 < s) :
    (∑' m : ℕ, 1 / (m : ℝ) ^ (2 * s)) ≤ ∑' m : ℕ, 1 / (m : ℝ) ^ (2 : ℝ) := by
  apply Summable.tsum_le_tsum _ (Real.summable_one_div_nat_rpow.mpr (by linarith))
    (Real.summable_one_div_nat_rpow.mpr (by norm_num))
  intro m
  rcases m with _ | m
  · simp [Real.zero_rpow (show 2*s ≠ 0 by linarith)]
  · apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (show 1 ≤ m+1 by omega)
    · linarith

lemma localEulerMajorant (p : ℕ) (hp : p.Prime) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (if p % 4 = 3 then (1 - x^2)⁻¹ else (1 - x)⁻¹)^2 ≤
    (if p = 2 then 2 else 1) * (1-x)⁻¹ *
      (1 - (ZMod.χ₄ p : ℝ)*x)⁻¹ * (1-x^2)⁻¹ := by
  have ha : 0 < 1 - x := by linarith
  have hb : 0 < 1 + x := by linarith
  have hc : 0 < 1 - x^2 := by nlinarith [mul_pos ha hb]
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  by_cases hp2 : p = 2
  · subst p
    norm_num
    field_simp
    nlinarith [mul_nonneg ha.le ha.le]
  · have hodd := hp.eq_two_or_odd.resolve_left hp2
    have his : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases his with h | h
    · simp [h, hp2, show ¬ p % 2 = 0 by omega]
      field_simp
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1-x))]
    · simp [h, hp2, show ¬ p % 2 = 0 by omega]
      field_simp
      ring_nf
      exact le_rfl


lemma harmonicOfFourFactors (S : ℕ → Prop) [DecidablePred S]
    (hprod : ∀ᶠ s : ℝ in 𝓝[>] 1,
      series S s ^ 2 ≤ 2 * (∑' m : ℕ, 1 / (m : ℝ) ^ (2*s)) *
        ‖chi4.LFunction (s : ℂ)‖ * ∑' m : ℕ, 1 / (m : ℝ) ^ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ ((Finset.range (N + 1)).filter S), (m : ℝ)⁻¹ ≤ C * Real.sqrt (Real.log N) := by
  let M := (∑' m : ℕ, 1 / (m : ℝ) ^ (2 : ℝ)) + 1
  have hZ : 0 ≤ ∑' m : ℕ, 1 / (m : ℝ) ^ (2 : ℝ) := tsum_nonneg (fun _ => by positivity)
  have hM : 0 < M := by dsimp [M]; positivity
  apply harmonicOfEulerComparison S (K := 2 * M * (‖chi4.LFunction 1‖ + 1)) (by positivity)
  filter_upwards [hprod, eventually_bounded_chi4, self_mem_nhdsWithin] with s hp hL hs
  have hs' : 1 < s := hs
  have hcor : (∑' m : ℕ, 1 / (m : ℝ) ^ (2*s)) ≤ M :=
    (correction_le_zeta_two hs').trans (by dsimp [M]; linarith)
  exact hp.trans (by gcongr)


abbrev admissible (n : ℕ) := ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)

lemma admissible_iff (n : ℕ) : admissible n ↔ ∀ q, q % 4 = 3 → Even (n.factorization q) := by
  constructor
  · intro h q hq
    by_cases hm : q ∈ n.primeFactors
    · rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hm)]
      exact h q hm hq
    · rw [Finsupp.notMem_support_iff.mp (show q ∉ n.factorization.support from hm)]
      simp
  · intro h q hm hq
    rw [← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hm)]
    exact h q hq

lemma admissible_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    admissible (a*b) ↔ admissible a ∧ admissible b := by
  simp only [admissible_iff, Nat.factorization_mul ha hb, Finsupp.add_apply]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁,h₂⟩ q hq => (h₁ q hq).add (h₂ q hq)⟩
  · intro q hq
    by_cases hqa : q ∈ a.primeFactors
    · have hqb := Finset.disjoint_left.mp hab.disjoint_primeFactors hqa
      simpa [Finsupp.notMem_support_iff.mp (show q ∉ b.factorization.support from hqb)] using h q hq
    · simp [Finsupp.notMem_support_iff.mp (show q ∉ a.factorization.support from hqa)]
  · intro q hq
    by_cases hqb : q ∈ b.primeFactors
    · have hqa := Finset.disjoint_left.mp hab.disjoint_primeFactors.symm hqb
      simpa [Finsupp.notMem_support_iff.mp (show q ∉ a.factorization.support from hqa)] using h q hq
    · simp [Finsupp.notMem_support_iff.mp (show q ∉ b.factorization.support from hqb)]

lemma admissible_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    admissible (p^k) ↔ (p % 4 = 3 → Even k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [admissible]
  simp [admissible, Nat.primeFactors_prime_pow hk hp, ← Nat.factorization_def _ hp,
    hp.factorization_self]

noncomputable def weight (s : ℝ) (n : ℕ) : ℝ := 1 / (n : ℝ)^s

lemma weight_mul (s : ℝ) (a b : ℕ) : weight s (a*b) = weight s a * weight s b := by
  simp [weight, Real.mul_rpow, Nat.cast_nonneg, mul_comm]

lemma weight_pow (s : ℝ) (p k : ℕ) : weight s (p^k) = (weight s p)^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [pow_succ, weight_mul, ih, pow_succ]

lemma weight_lt_one {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    weight s p < 1 := by
  apply (div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _)).mpr
  exact Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)

lemma evenGeom {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (∑' k : ℕ, if Even k then x^k else 0) = (1-x^2)⁻¹ := by
  let f (k : ℕ) := if Even k then x^k else 0
  have hsum : HasSum (fun k : ℕ => f (2*k)) (1-x^2)⁻¹ := by
    simpa [f, pow_mul] using hasSum_geometric_of_lt_one (sq_nonneg x)
      (show x^2 < 1 by nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)])
  have hod : HasSum (fun k : ℕ => f (2*k+1)) 0 := by
    simp [f]
  simpa using (hsum.even_add_odd hod).tsum_eq

lemma admissibleEuler {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => if p.val % 4 = 3 then (1-(weight s p)^2)⁻¹ else (1-weight s p)⁻¹)
      (series admissible s) := by
  let f (n : ℕ) := if admissible n then weight s n else 0
  have hsn : s ≠ 0 := by linarith
  have hz : f 0 = 0 := by simp [f, weight, Real.zero_rpow hsn]
  have h1 : f 1 = 1 := by simp [f, weight, admissible]
  have hm {a b : ℕ} (hab : a.Coprime b) : f (a*b) = f a * f b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [hz]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [hz]
    simp only [f, admissible_mul ha hb hab, weight_mul]
    split_ifs <;> simp_all
  have hsum : Summable (fun n : ℕ => ‖f n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (Real.summable_one_div_nat_rpow.mpr hs)
    intro n
    by_cases h : admissible n
    · change ‖if admissible n then weight s n else 0‖ ≤ 1/(n:ℝ)^s
      rw [if_pos h, weight, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · change ‖if admissible n then weight s n else 0‖ ≤ 1/(n:ℝ)^s
      rw [if_neg h, norm_zero]; positivity
  have hp := EulerProduct.eulerProduct_hasProd h1 @hm hsum hz
  apply hp.congr_fun
  intro p
  have hnon : 0 ≤ weight s p := by dsimp [weight]; positivity
  simp only [f, admissible_prime_pow p.prop, weight_pow]
  by_cases h : p.val % 4 = 3
  · simp [h, evenGeom hnon (weight_lt_one hs p.prop)]
  · simp [h, tsum_geometric_of_lt_one hnon (weight_lt_one hs p.prop)]


lemma zetaProdWeight {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => (1-weight s p)⁻¹) (∑' m : ℕ, 1/(m:ℝ)^s) := by
  have hsn : s ≠ 0 := by linarith
  have hsum : Summable (fun n : ℕ => ‖weight s n‖) := by
    simpa only [weight, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))] using
      (show Summable (fun n : ℕ => 1/(n:ℝ)^s) from Real.summable_one_div_nat_rpow.mpr hs)
  apply (EulerProduct.eulerProduct_hasProd (f := weight s) (by simp [weight])
    (fun {a b} _ => weight_mul s a b) hsum (by simp [weight, Real.zero_rpow hsn])).congr_fun
  intro p
  rw [show (fun k : ℕ => weight s (p.val ^ k)) = (fun k : ℕ => (weight s p)^k) by
    funext k; exact weight_pow s p k]
  exact (tsum_geometric_of_lt_one (by dsimp [weight]; positivity) (weight_lt_one hs p.prop)).symm

lemma weight_double (s : ℝ) (p : Nat.Primes) : weight (2*s) p = (weight s p)^2 := by
  have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  simp [weight, two_mul, Real.rpow_add hpos, sq]

lemma chi4ProdWeight {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => |(1 - (ZMod.χ₄ p : ℝ) * weight s p)⁻¹|)
      ‖chi4.LFunction (s : ℂ)‖ := by
  have hre : 1 < (s : ℂ).re := hs
  rw [DirichletCharacter.LFunction_eq_LSeries chi4 hre]
  apply (chi4.LSeries_eulerProduct_hasProd hre).norm.congr_fun
  intro p
  have hx : ((weight s p : ℝ) : ℂ) = (p.val : ℂ) ^ (-(s : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
    simp [weight]
  have hχ : (((ZMod.χ₄ p : ℤ) : ℝ) : ℂ) = chi4 p := by simp [chi4, MulChar.ringHomComp_apply]
  have hv : (((1 - (ZMod.χ₄ p : ℝ) * weight s p)⁻¹ : ℝ) : ℂ) =
      (1 - chi4 p * (p.val : ℂ)^(-(s : ℂ)))⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, hχ, hx]
  rw [← hv, Complex.norm_real, Real.norm_eq_abs]

lemma actualEulerComparison {s : ℝ} (hs : 1 < s) :
    series admissible s ^ 2 ≤ 2 * (∑' m : ℕ, 1 / (m : ℝ) ^ (2*s)) *
      ‖chi4.LFunction (s : ℂ)‖ * ∑' m : ℕ, 1 / (m : ℝ) ^ s := by
  let l (p : Nat.Primes) := if p.val % 4 = 3 then (1-(weight s p)^2)⁻¹ else (1-weight s p)⁻¹
  let b (p : Nat.Primes) : ℝ := if p.val = 2 then 2 else 1
  have htwo : HasProd b 2 := by
    apply (hasProd_ite_eq (⟨2, Nat.prime_two⟩ : Nat.Primes) (2:ℝ)).congr_fun
    intro p
    simp [b, Subtype.ext_iff]
  have he : HasProd l (series admissible s) := admissibleEuler hs
  have hright := ((htwo.mul (zetaProdWeight (s := 2*s) (by linarith))).mul
    (chi4ProdWeight hs)).mul (zetaProdWeight hs)
  rw [sq]
  apply le_of_tendsto_of_tendsto' (he.mul he) hright
  intro d
  apply Finset.prod_le_prod
  · intro p _
    exact mul_self_nonneg (l p)
  · intro p _
    let x := weight s p
    have hx : 0 ≤ x := by dsimp [x,weight]; positivity
    have hx1 : x < 1 := weight_lt_one hs p.prop
    have hb : 0 ≤ b p := by dsimp [b]; split <;> norm_num
    have hx2 : 0 < 1-x^2 := by nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
    change l p * l p ≤ b p * (1-weight (2*s) p)⁻¹ * |(1-(ZMod.χ₄ p : ℝ)*x)⁻¹| * (1-x)⁻¹
    rw [weight_double]
    calc
      _ ≤ b p * (1-x)⁻¹ * (1-(ZMod.χ₄ p : ℝ)*x)⁻¹ * (1-x^2)⁻¹ := by
        simpa only [l, b, x, sq] using localEulerMajorant p.val p.prop hx hx1
      _ ≤ b p * (1-x)⁻¹ * |(1-(ZMod.χ₄ p : ℝ)*x)⁻¹| * (1-x^2)⁻¹ := by
        gcongr
        exact le_abs_self _
      _ = _ := by ring

lemma harmonicActual :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ ((Finset.range (N + 1)).filter admissible), (m : ℝ)⁻¹ ≤
        C * Real.sqrt (Real.log N) := by
  apply harmonicOfFourFactors
  filter_upwards [self_mem_nhdsWithin] with s hs using actualEulerComparison hs

end Grid604Harmonic

/- The sum of the full logarithms of prime powers up to X is O(X). -/

open Finset Chebyshev ArithmeticFunction

namespace OMA.Grid604

theorem prime_power_log_sum_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (∑ d ∈ Ioc 0 X with IsPrimePow d, Real.log (d : ℝ)) ≤ C * X := by
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 4 + 2 * |B| / Real.log 2, by positivity, ?_⟩
  intro X
  let A := Real.log X / Real.log 2
  have hA : 0 ≤ A := div_nonneg (Real.log_natCast_nonneg _) htwo.le
  let primeLog (d : ℕ) : ℝ := if d.Prime then Real.log d else 0
  have hcmp (d : ℕ) (hd : d ∈ Ioc 0 X) :
      (if IsPrimePow d then Real.log d else 0) ≤
        primeLog d + A * (vonMangoldt d - primeLog d) := by
    by_cases hp : d.Prime
    · simp [primeLog, hp, hp.isPrimePow, vonMangoldt_apply_prime hp]
    by_cases hq : IsPrimePow d
    · simp only [hq, if_true, primeLog, hp, if_false, sub_zero, zero_add]
      have hmin : Real.log 2 ≤ vonMangoldt d := by
        rw [vonMangoldt_apply, if_pos hq]
        apply Real.log_le_log (by norm_num)
        exact_mod_cast (Nat.minFac_prime hq.ne_one).two_le
      calc Real.log d ≤ Real.log X := Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hd).1)
            (by exact_mod_cast (mem_Ioc.mp hd).2)
           _ = A * Real.log 2 := by dsimp [A]; field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hmin hA
    · simp [primeLog, hp, hq, vonMangoldt_eq_zero_iff.mpr hq]
  have htheta : (∑ d ∈ Ioc 0 X, primeLog d) = theta X := by
    simp [Chebyshev.theta, sum_filter, primeLog]
  have hpsi : (∑ d ∈ Ioc 0 X, vonMangoldt d) = psi X := by simp [Chebyshev.psi]
  have hsum : (∑ d ∈ Ioc 0 X with IsPrimePow d, Real.log (d : ℝ)) ≤
      theta X + A * (psi X - theta X) := by
    rw [sum_filter, ← htheta, ← hpsi, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_le_sum hcmp
  have hx : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log X ≤ 2 * Real.sqrt X := by
    linarith [Real.log_le_self (Real.sqrt_nonneg X), Real.log_sqrt hx]
  have habs : psi X - theta X ≤ |B| * Real.sqrt X :=
    (hB X).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  calc
    _ ≤ theta X + A * (psi X - theta X) := hsum
    _ ≤ Real.log 4 * X + (2 * Real.sqrt X / Real.log 2) * (|B| * Real.sqrt X) := by
      refine add_le_add (theta_le_log4_mul_x hx) ?_
      exact (mul_le_mul_of_nonneg_left habs hA).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlog htwo.le) (by positivity))
    _ = _ := by
      ring_nf
      rw [Real.sq_sqrt hx]

end OMA.Grid604

/- Strip the entire prime-power component from a sum of two squares, then sum over its complement. -/

namespace OMA.Grid604Weighted

open Finset Filter

private abbrev admissible (n : ℕ) :=
  ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)

private theorem admissible_ordCompl {n : ℕ} (hn : admissible n) (p : ℕ) :
    admissible (ordCompl[p] n) := by
  intro q hq hmod
  have hpq := Nat.prime_of_mem_primeFactors hq
  rw [← Nat.factorization_def _ hpq, Nat.factorization_ordCompl]
  by_cases he : q = p
  · simp [he]
  · rw [Finsupp.erase_ne he]
    have hqn : q ∈ n.primeFactors := by
      have hne : n ≠ 0 := by rintro rfl; simp at hq
      exact Nat.mem_primeFactors.mpr ⟨hpq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.ordCompl_dvd n p), hne⟩
    rw [Nat.factorization_def _ hpq]
    exact hn q hqn hmod

private theorem component_sum (n : ℕ) :
    Real.log n = ∑ p ∈ n.primeFactors, Real.log (ordProj[p] n : ℕ) := by
  rw [Real.log_nat_eq_sum_factorization]
  simp [Finsupp.sum, Real.log_pow]

private abbrev Index := Σ _ : ℕ, ℕ

private def strip (x : Index) : Index := ⟨ordCompl[x.2] x.1, ordProj[x.2] x.1⟩

private theorem strip_injective {S : Finset ℕ} :
    Set.InjOn strip (S.sigma Nat.primeFactors) := by
  intro ⟨m,p⟩ hmp ⟨n,q⟩ hnq he
  have hp := (mem_sigma.mp hmp).2
  have hq := (mem_sigma.mp hnq).2
  have hc : ordCompl[p] m = ordCompl[q] n := congrArg (fun z : Index => z.1) he
  have hd : ordProj[p] m = ordProj[q] n := congrArg (fun z : Index => z.2) he
  have hmn : m = n := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self m p, hc, hd, Nat.ordProj_mul_ordCompl_eq_self]
  have hpow {v r : ℕ} (h : r ∈ v.primeFactors) : (ordProj[r] v).minFac = r :=
    (Nat.prime_of_mem_primeFactors h).pow_minFac (Finsupp.mem_support_iff.mp h)
  have hpq := (hpow hp).symm.trans ((congrArg Nat.minFac hd).trans (hpow hq))
  subst n q
  rfl

private noncomputable def admissibleSet (N : ℕ) := (range (N+1)).filter admissible

private theorem component_bound (N : ℕ) :
    ∑ n ∈ admissibleSet N, Real.log n ≤
      ∑ m ∈ admissibleSet N, ∑ d ∈ (Ioc 0 (N/m)).filter IsPrimePow, Real.log d := by
  classical
  let S := admissibleSet N
  let A : Finset Index := S.sigma Nat.primeFactors
  let B : Finset Index := S.sigma (fun m => (Ioc 0 (N/m)).filter IsPrimePow)
  have hsub : A.image strip ⊆ B := by
    intro z hz
    obtain ⟨⟨n,p⟩, hnp, rfl⟩ := mem_image.mp hz
    obtain ⟨hn, hp⟩ := mem_sigma.mp hnp
    obtain ⟨hN, ha⟩ := mem_filter.mp hn
    have hle : n ≤ N := by simpa using hN
    have hn0 := (Nat.mem_primeFactors.mp hp).2.2
    have hcp := Nat.ordCompl_pos p hn0
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.ordCompl_le n p).trans hle)),
      admissible_ordCompl ha p⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.ordProj_pos n p, ?_⟩, ?_⟩⟩
    · exact (Nat.le_div_iff_mul_le hcp).mpr ((Nat.ordProj_mul_ordCompl_eq_self n p).le.trans hle)
    · exact ⟨p, n.factorization p, Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp),
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp), rfl⟩
  calc
    _ = ∑ x ∈ A, Real.log (strip x).2 := by
      rw [Finset.sum_sigma]
      exact sum_congr rfl (fun n _ => component_sum n)
    _ = ∑ y ∈ A.image strip, Real.log y.2 :=
      (sum_image (f := fun y : Index => Real.log y.2) (strip_injective (S := S))).symm
    _ ≤ ∑ y ∈ B, Real.log y.2 := sum_le_sum_of_subset_of_nonneg hsub
      (fun y _ _ => Real.log_natCast_nonneg y.2)
    _ = _ := Finset.sum_sigma ..

theorem weighted_of_primePowers
    (hprime : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (∑ d ∈ (Ioc 0 X).filter IsPrimePow, Real.log (d : ℝ)) ≤ C * X) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let S := ((range (N + 1)).filter fun m =>
        ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m))
      (∑ m ∈ S, Real.log m) ≤ D * N * ∑ m ∈ S, (m : ℝ)⁻¹ := by
  obtain ⟨C, hC, h⟩ := hprime
  refine ⟨C, hC, Eventually.of_forall fun N => ?_⟩
  change _ ≤ _ * ∑ m ∈ admissibleSet N, (m : ℝ)⁻¹
  rw [Finset.mul_sum]
  apply (component_bound N).trans
  apply sum_le_sum
  intro m _
  calc
    _ ≤ _ := h (N/m)
    _ ≤ C * ((N:ℝ)/m) := mul_le_mul_of_nonneg_left Nat.cast_div_le hC.le
    _ = _ := by ring

end OMA.Grid604Weighted

namespace Fleet661

open Filter Asymptotics

/-- Analytic upper bound for the finite norm index in the verified quotient theorem. -/
theorem representedNatUpTo_card_isBigO :
    (fun N : ℕ => ((representedNatUpTo N).card : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (Real.log N).sqrt) := by
  have hb := OMA.Grid89.count_asymptotic Grid604Harmonic.harmonicActual
    (OMA.Grid604Weighted.weighted_of_primePowers OMA.Grid604.prime_power_log_sum_linear)
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp hb
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN
  have hsub : representedNatUpTo N ⊆
      (Finset.range (N+1)).filter (fun m => ∀ q ∈ m.primeFactors,
        q % 4 = 3 → Even (padicValNat q m)) := by
    intro t ht
    obtain ⟨htN,htsq⟩ := mem_representedNatUpTo.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.eq_sq_add_sq_iff.mp htsq⟩
  have hle : ((representedNatUpTo N).card : ℝ) ≤
      (((Finset.range (N+1)).filter (fun m => ∀ q ∈ m.primeFactors,
        q % 4 = 3 → Even (padicValNat q m))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  change ‖((representedNatUpTo N).card : ℝ)‖ ≤ C * ‖(N:ℝ)/(Real.log N).sqrt‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle.trans (by simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hN)

end Fleet661


namespace Fleet661

open Filter Asymptotics

/-- A fixed modulus depending on the desired accuracy gives exact planar masks
of cardinalities n and floor(n/H) for every sufficiently large n. -/
theorem unequal_planar_masks_fixed_imbalance :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧ B.card = n/H ∧
        Disjoint A B ∧ ((Erdos661.crossDistanceSet A B).card : ℝ) ≤
          ε*((n:ℝ)/(Real.log (n:ℝ)).sqrt) := by
  classical
  obtain ⟨C,hC,bound⟩ := representedNatUpTo_card_isBigO.exists_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound.bound
  intro ε hε
  obtain ⟨mp,_,_,hRep,hRatio⟩ := exists_split_squarefree_normZeroResidues_ratio_gt
    (16*(C+1)/ε)
  let M : ℕ := mp
  have hM : 0 < M := mp.property
  let : NeZero M := ⟨hM.ne'⟩
  let H : ℕ := (normZeroResidues (ZMod M)).card-1
  have hRatio' : 16*(C+1)/ε < (H:ℝ)/(M:ℝ) := hRatio
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hbudget := unequal_palette_real_ratio_budget hε hMR hRatio'
  have hHR : (0:ℝ) < H := by
    by_contra! hneg
    have hz := div_nonpos_of_nonpos_of_nonneg hneg hMR.le
    have hpos : 0 < 16*(C+1)/ε := by positivity
    linarith
  have hH : 0 < H := by exact_mod_cast hHR
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop (H^2),eventually_ge_atTop (H*N),
    eventually_ge_atTop (H*2),eventually_ge_atTop (2:ℕ)] with n hHn hHN hH2 hn
  let T := (n/H).sqrt+1
  let X := 2*M*T^2
  have hlarge := interpolation_color_card_lower H n T hH rfl
  have hsmall : n/H ≤ T^2 := (Nat.lt_succ_sqrt' (n/H)).le
  have hcap := interpolation_color_card_upper H n T hH hHn rfl
  have hNX := interpolation_count_threshold H M n T X N hH hM hHN rfl rfl
  have h2X := interpolation_count_threshold H M n T X 2 hH hM hH2 rfl rfl
  have hXX := interpolation_n_le_X_sq H M n T X hH hM hHn rfl rfl
  have hlogs := sqrt_log_le_two_mul_sqrt_log_of_le_sq n X hn hXX
  have hsn : 0 < Real.sqrt (Real.log (n:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hsX : 0 < Real.sqrt (Real.log (X:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  have hSXN : H*X ≤ 8*M*n := by
    calc
      H*X = 2*M*(H*T^2) := by dsimp [X]; ring
      _ ≤ 2*M*(4*n) := Nat.mul_le_mul_left _ hcap
      _ = _ := by ring
  have hSXR : (H:ℝ)*(X:ℝ) ≤ 8*(M:ℝ)*(n:ℝ) := by exact_mod_cast hSXN
  have hanalytic : ((representedNatUpTo X).card : ℝ) ≤ C*((X:ℝ)/(Real.log (X:ℝ)).sqrt) := by
    have hx := hN X hNX
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg X) hsX.le)] using hx
  obtain ⟨A,B,ha,hb,hd,hpal⟩ := exists_unequal_normZero_plane_colors M T hRep
  apply exists_plane_colors_of_card_le (A:=A) (B:=B) (n:=n) (m:=n/H)
  · exact ha.symm ▸ hlarge
  · exact hb.symm ▸ hsmall
  · exact hd
  · have hpalR : ((Erdos661.crossDistanceSet A B).card : ℝ) ≤
        ((representedNatUpTo X).card : ℝ) := by exact_mod_cast hpal
    exact hpalR.trans (hanalytic.trans (unequal_palette_interpolation_real hC hε hHR hMR.le
      (Nat.cast_nonneg n) (Nat.cast_nonneg X) hsn hsX hlogs hSXR hbudget))

/-- Given any prescribed divergence h(n) to infinity, there are, for every
large n at every fixed positive accuracy, disjoint n- and floor(n/h(n))-point
planar sets beating the classical scale of the larger color. -/
theorem unequal_planar_masks_any_divergent_imbalance (h : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧ B.card = n/(h n) ∧
        Disjoint A B ∧ ((Erdos661.crossDistanceSet A B).card : ℝ) ≤
          ε*((n:ℝ)/(Real.log (n:ℝ)).sqrt) :=
  exists_plane_colors_variable_imbalance (fun n : ℕ => (n:ℝ)/(Real.log (n:ℝ)).sqrt)
    h hh unequal_planar_masks_fixed_imbalance

end Fleet661


namespace Fleet661

open Filter Asymptotics

/-- Independent color sizes in the same Euclidean minimum as Erdős 661. -/
noncomputable def unequalCrossMinimum (n m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ B.card = m ∧ Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = k}

theorem unequalCrossMinimum_diagonal (n : ℕ) : unequalCrossMinimum n n =
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n := rfl

theorem unequalCrossMinimum_attained (n m : ℕ) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧ B.card = m ∧
      Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = unequalCrossMinimum n m := by
  classical
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) (n+m)
  obtain ⟨A,hAP,ha⟩ := Finset.exists_subset_card_eq (show n ≤ P.card by omega)
  have hb : (P \ A).card = m := by rw [Finset.card_sdiff_of_subset hAP]; omega
  exact Nat.sInf_mem (s := {k : ℕ | ∃ U V : Finset (EuclideanSpace ℝ (Fin 2)),
    U.card = n ∧ V.card = m ∧ Disjoint U V ∧ (Erdos661.crossDistanceSet U V).card = k})
    ⟨_, A, P \ A, ha, hb, Finset.disjoint_sdiff, rfl⟩

theorem unequalCrossMinimum_le_of_large_masks {n m : ℕ}
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (ha : n ≤ A.card) (hb : m ≤ B.card)
    (hd : Disjoint A B) :
    unequalCrossMinimum n m ≤ (Erdos661.crossDistanceSet A B).card := by
  classical
  obtain ⟨U,hUA,hu⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨V,hVB,hv⟩ := Finset.exists_subset_card_eq hb
  have huv : Disjoint U V := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp hd (hUA hx) (hVB hy)
  exact (Nat.sInf_le (s := {k : ℕ | ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ B.card = m ∧ Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = k})
    ⟨U,V,hu,hv,huv,rfl⟩).trans (Finset.card_le_card (crossDistanceSet_mono hUA hVB))

/-- For every prescribed smaller color of size m(n)=o(n), the exact two-color
minimum is little-o of the classical scale measured at the larger color. -/
theorem unequalCrossMinimum_isLittleO_of_small_side (m : ℕ → ℕ)
    (hm : (fun n : ℕ => (m n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun n : ℕ => (unequalCrossMinimum n (m n) : ℝ))
        =o[atTop] (fun n : ℕ => (n:ℝ)/(Real.log (n:ℝ)).sqrt) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨H,hH,hw⟩ := unequal_planar_masks_fixed_imbalance ε hε
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hmH := hm.def (show 0 < (1:ℝ)/(H:ℝ) by positivity)
  filter_upwards [hw,hmH] with n hcfg hsmall
  obtain ⟨A,B,ha,hb,hd,hk⟩ := hcfg
  have hmr : (m n : ℝ) ≤ (n:ℝ)/(H:ℝ) := by
    calc
      (m n : ℝ) ≤ (1/(H:ℝ))*(n:ℝ) := by
        simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hsmall
      _ = _ := by ring
  have hmul : m n * H ≤ n := by exact_mod_cast (le_div_iff₀ hHR).mp hmr
  have hsub : m n ≤ n/H := (Nat.le_div_iff_mul_le hH).mpr hmul
  have hcard := unequalCrossMinimum_le_of_large_masks (n := n) (m := m n)
    ha.ge (hsub.trans hb.ge) hd
  change ‖(unequalCrossMinimum n (m n):ℝ)‖ ≤ ε*‖(n:ℝ)/(Real.log (n:ℝ)).sqrt‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
  exact (show (unequalCrossMinimum n (m n):ℝ) ≤ ((Erdos661.crossDistanceSet A B).card:ℝ)
    by exact_mod_cast hcard).trans hk

end Fleet661

namespace Fleet661

open Filter Asymptotics

/-- A uniform gain with one fixed positive fraction of the larger color is
equivalent to the original balanced little-o bound. -/
theorem balanced_littleO_iff_one_fixed_imbalance :
    ((fun n : ℕ => (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) ↔
    ∃ H : ℕ, 0 < H ∧
      (fun n : ℕ => (unequalCrossMinimum n (n / H) : ℝ))
        =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  constructor
  · intro h
    refine ⟨1, by decide, ?_⟩
    simpa only [Nat.div_one, unequalCrossMinimum_diagonal] using h
  · rintro ⟨H,hH,h⟩
    have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hεH : 0 < ε / (H : ℝ) := div_pos hε hHR
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (h.def hεH)
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hcap : n ≤ n * H := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hH
    have hdiv : n * H / H = n := Nat.mul_div_cancel n hH
    have hval := hN (n*H) (hn.trans hcap)
    change ‖(unequalCrossMinimum (n*H) (n*H/H) : ℝ)‖ ≤
      ε/(H:ℝ)*‖((n*H:ℕ):ℝ)/Real.sqrt (Real.log ((n*H:ℕ):ℝ))‖ at hval
    rw [hdiv, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))] at hval
    obtain ⟨A,B,ha,hb,hd,hk⟩ := unequalCrossMinimum_attained (n*H) n
    have hmin := minimalCrossDistances_le_of_large_disjoint n A B (hcap.trans ha.ge) hb.ge hd
    rw [hk] at hmin
    have hs := erdosScale_le_of_bounded_capacity n (n*H) (H:ℝ) hn2 hcap hHR.le
      (by rw [Nat.cast_mul, mul_comm])
    change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
      ε * ‖(n : ℝ)/Real.sqrt (Real.log (n : ℝ))‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ (unequalCrossMinimum (n*H) n : ℝ) := by exact_mod_cast hmin
      _ ≤ _ := hval
      _ ≤ (ε/(H:ℝ))*((H:ℝ)*((n:ℝ)/Real.sqrt (Real.log (n:ℝ)))) :=
        mul_le_mul_of_nonneg_left hs hεH.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hHR.ne']

end Fleet661

namespace Fleet661

open Filter Asymptotics

/-- A divisor chosen separately for each accuracy suffices if the bound on the
unequal configuration includes the reciprocal of that divisor. -/
theorem balanced_littleO_iff_accuracy_dependent_imbalance :
    ((fun n : ℕ => (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) ↔
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      (unequalCrossMinimum n (n / H) : ℝ) ≤
        (ε / (H : ℝ)) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  constructor
  · intro h ε hε
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    filter_upwards [h.def hε] with n hn
    change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
      ε * ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖ at hn
    simpa only [Nat.div_one, unequalCrossMinimum_diagonal, Nat.cast_one, div_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))] using hn
  · intro h
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨H,hH,hgood⟩ := h ε hε
    have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
    have hεH : 0 < ε / (H : ℝ) := div_pos hε hHR
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hgood
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hcap : n ≤ n * H := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hH
    have hdiv : n * H / H = n := Nat.mul_div_cancel n hH
    have hval := hN (n * H) (hn.trans hcap)
    rw [hdiv] at hval
    obtain ⟨A,B,ha,hb,hd,hk⟩ := unequalCrossMinimum_attained (n * H) n
    have hmin := minimalCrossDistances_le_of_large_disjoint n A B
      (hcap.trans ha.ge) hb.ge hd
    rw [hk] at hmin
    have hs := erdosScale_le_of_bounded_capacity n (n * H) (H : ℝ) hn2 hcap hHR.le
      (by rw [Nat.cast_mul, mul_comm])
    change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
      ε * ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ (unequalCrossMinimum (n * H) n : ℝ) := by exact_mod_cast hmin
      _ ≤ _ := hval
      _ ≤ (ε / (H : ℝ)) * ((H : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hs hεH.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hHR.ne']

end Fleet661

namespace Fleet661

/-- The tags are chosen so every prime divisor exceeds twice the number of tags. -/
def primorialSplitTag (r i : ℕ) : ℕ :=
  ((primorial (2*r)) * (i+1))^2 + 1

lemma primorialSplitTag_cast {r i p : ℕ} (hd : p ∣ primorialSplitTag r i) :
    (((primorial (2*r)) : ZMod p) * ((i+1 : ℕ) : ZMod p))^2 + 1 = 0 := by
  calc
    _ = Nat.castRingHom (ZMod p) (((primorial (2*r)) * (i+1))^2+1) := by
      rw [map_add, map_pow, map_mul, map_one]
      rfl
    _ = 0 := (CharP.cast_eq_zero_iff (ZMod p) p (primorialSplitTag r i)).mpr hd

lemma primorialSplitTag_large_prime {r i p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ primorialSplitTag r i) : 2*r < p := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := primorialSplitTag_cast hd
  by_contra! hle
  have hf := (ZMod.natCast_eq_zero_iff (primorial (2*r)) p).2 (hp.dvd_primorial_iff.mpr hle)
  simp only [hf, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add] at hz
  exact one_ne_zero hz

lemma primorialSplitTag_prime_mod_four {r i p : ℕ} (hi : i < r) (hp : Nat.Prime p)
    (hd : p ∣ primorialSplitTag r i) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := primorialSplitTag_cast hd
  have hneg : IsSquare (-1 : ZMod p) := by
    refine ⟨((primorial (2*r)) : ZMod p) * ((i+1 : ℕ) : ZMod p), ?_⟩
    linear_combination -hz
  have h3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg
  have hlarge := primorialSplitTag_large_prime hp hd
  have h2 : p ≠ 2 := by omega
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr h2
  omega

lemma primorialSplitTag_common_prime {r i j p : ℕ} (hi : i < r) (hj : j < r)
    (hp : Nat.Prime p) (hdi : p ∣ primorialSplitTag r i) (hdj : p ∣ primorialSplitTag r j) :
    i = j := by
  let : Fact p.Prime := ⟨hp⟩
  let u : ZMod p := ((i+1 : ℕ) : ZMod p)
  let v : ZMod p := ((j+1 : ℕ) : ZMod p)
  let b : ZMod p := ((primorial (2*r)) : ZMod p)
  have hui : (b*u)^2+1=0 := primorialSplitTag_cast hdi
  have hvj : (b*v)^2+1=0 := primorialSplitTag_cast hdj
  have hb : b ≠ 0 := by
    intro he
    rw [he, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add] at hui
    exact one_ne_zero hui
  have hbig := primorialSplitTag_large_prime hp hdi
  have hfac : b^2 * ((u-v)*(u+v)) = 0 := by linear_combination hui - hvj
  obtain hminus | hplus := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hb))
  · have heq : ((i+1 : ℕ) : ZMod p) = ((j+1 : ℕ) : ZMod p) := sub_eq_zero.mp hminus
    have hh := (ZMod.natCast_eq_natCast_iff' (i+1) (j+1) p).mp heq
    rw [Nat.mod_eq_of_lt (show i+1 < p by omega),
      Nat.mod_eq_of_lt (show j+1 < p by omega)] at hh
    omega
  · have hz : (((i+1) + (j+1) : ℕ) : ZMod p) = 0 := by
      change ((i+1 : ℕ) : ZMod p) + ((j+1 : ℕ) : ZMod p) = 0 at hplus
      rw [Nat.cast_add]
      exact hplus
    have hdiv := (ZMod.natCast_eq_zero_iff _ p).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i+1+(j+1))
      (by omega : i+1+(j+1) < p) hdiv).elim

/-- Construct r distinct split primes, individually and multiplicatively bounded,
using the tags 1+(i primorial(2r))². -/
theorem exists_bounded_splitPrime_family (r : ℕ) :
    ∃ P : Finset ℕ, P.card = r ∧
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1 ∧ 2*r < p ∧
        p ≤ ((4^(2*r))*r)^2+1) ∧
      (∏ p ∈ P, p) ≤ (((4^(2*r))*r)^2+1)^r := by
  classical
  let f : ℕ → ℕ := fun i => (primorialSplitTag r i).minFac
  let P := (Finset.range r).image f
  have htag (i : ℕ) : 1 < primorialSplitTag r i := by
    unfold primorialSplitTag
    have hp : 0 < (primorial (2*r)) * (i+1) := Nat.mul_pos (primorial_pos _) (by omega)
    have hs := Nat.pow_pos hp (n := 2)
    omega
  have hprime (i : ℕ) : Nat.Prime (f i) := Nat.minFac_prime (ne_of_gt (htag i))
  have hdvd (i : ℕ) : f i ∣ primorialSplitTag r i := Nat.minFac_dvd _
  have hc : P.card = r := by
    change ((Finset.range r).image f).card = r
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    exact primorialSplitTag_common_prime (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (hprime i) (hdvd i) (by rw [heq]; exact hdvd j)
  have hspec : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1 ∧ 2*r < p ∧
      p ≤ ((4^(2*r))*r)^2+1 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hir := Finset.mem_range.mp hi
    have hfac : primorial (2*r) * (i+1) ≤ 4^(2*r)*r :=
      Nat.mul_le_mul (primorial_le_four_pow _) (by omega)
    have hle : primorialSplitTag r i ≤ ((4^(2*r))*r)^2+1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left hfac 2) 1
    exact ⟨hprime i, primorialSplitTag_prime_mod_four hir (hprime i) (hdvd i),
      primorialSplitTag_large_prime (hprime i) (hdvd i),
      (Nat.minFac_le (Nat.zero_lt_one.trans (htag i))).trans hle⟩
  refine ⟨P,hc,hspec,?_⟩
  calc
    (∏ p ∈ P, p) ≤ ∏ _p ∈ P, (((4^(2*r))*r)^2+1) :=
      Finset.prod_le_prod' (fun p hp => (hspec p hp).2.2.2)
    _ = (((4^(2*r))*r)^2+1)^r := by rw [Finset.prod_const, hc]

end Fleet661

namespace Fleet661

/-- A finite lower bound for the loss from replacing the factors 2p by 2p−1.
The estimate keeps the factor 2^r to within an absolute factor. -/
lemma large_split_factors_product_lower (P : Finset ℕ) (r : ℕ)
    (hr : 0 < r) (hcard : P.card = r) (hp : ∀ p ∈ P, 2*r < p) :
    3 * 2^r * (∏ p ∈ P, p) ≤ 4 * (∏ p ∈ P, (2*p - 1)) := by
  classical
  have claim (S : Finset ℕ) (hS : ∀ p ∈ S, 2*r < p) :
      (4*(r : ℝ) - S.card) * (∏ p ∈ S, (2*(p : ℝ))) ≤
        4*(r : ℝ) * (∏ p ∈ S, (2*(p : ℝ)-1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hps ih =>
      have hpl := hS p (Finset.mem_insert_self p S)
      have hpl' : 2*(r : ℝ) < (p : ℝ) := by exact_mod_cast hpl
      have hs' := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have h1 := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 2*(p : ℝ)-1 by
        have hpo : 1 ≤ p := by omega
        have hpo' : (1 : ℝ) ≤ p := by exact_mod_cast hpo
        linarith)
      have hcoeff : (4*(r : ℝ) - ((S.card : ℝ)+1))*(2*(p : ℝ)) ≤
          (4*(r : ℝ) - S.card)*(2*(p : ℝ)-1) := by
        nlinarith [show 0 ≤ (S.card : ℝ) by positivity]
      have hprod : 0 ≤ ∏ q ∈ S, (2*(q : ℝ)) :=
        Finset.prod_nonneg fun q _ => by positivity
      have h2 := mul_le_mul_of_nonneg_right hcoeff hprod
      rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, Finset.prod_insert hps]
      push_cast
      nlinarith only [h1, h2]
  have hc := claim P hp
  rw [hcard] at hc
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc' : 3*(∏ p ∈ P, (2*(p : ℝ))) ≤ 4*(∏ p ∈ P, (2*(p : ℝ)-1)) := by
    by_contra! hstrict
    have hbad := mul_lt_mul_of_pos_left hstrict hr'
    nlinarith only [hc, hbad]
  have hcast : (∏ p ∈ P, (2*(p : ℝ)-1)) = ∏ p ∈ P, ((2*p - 1 : ℕ) : ℝ) := by
    apply Finset.prod_congr rfl
    intro p hpP
    have hp0 := hp p hpP
    simp only [Nat.cast_sub (show 1 ≤ 2*p by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hcast] at hc'
  have hnat : 3*(2^r*(∏ p ∈ P, p)) ≤ 4*(∏ p ∈ P, (2*p-1)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using hc'
  simpa only [mul_assoc] using hnat

end Fleet661

namespace Fleet661

open scoped BigOperators

/-- The bounded split-prime family yields a palette cutoff depending only on
the large population n and the number r of selected split primes. -/
theorem bounded_split_family_planar_masks (r : ℕ) (hr : 0 < r) :
    ∃ H : ℕ, 0 < H ∧ H ≤ (2 * (((4^(2*r))*r)^2 + 1))^r ∧
      ∀ n : ℕ, H^2 ≤ n →
        ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
          A.card = n ∧ B.card = n/H ∧ Disjoint A B ∧
          (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (16*n/2^r)).card := by
  classical
  obtain ⟨P,hcard,hspec,_⟩ := exists_bounded_splitPrime_family r
  let M : ℕ := ∏ p ∈ P, p
  let F : ℕ := ∏ p ∈ P, (2*p-1)
  let H := F-1
  let Q := ((4^(2*r))*r)^2+1
  have hP : ∀ p ∈ P, p.Prime ∧ p%4=1 := fun p hp => ⟨(hspec p hp).1,(hspec p hp).2.1⟩
  have hM : 0 < M := Finset.prod_pos fun p hp => (hP p hp).1.pos
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨p₀,hp₀⟩ := Finset.card_pos.mp (show 0 < P.card by rwa [hcard])
  have hMdvd : p₀ ∣ M := Finset.dvd_prod_of_mem (fun p : ℕ => p) hp₀
  have hMtwo := (hP p₀ hp₀).1.two_le.trans (Nat.le_of_dvd hM hMdvd)
  have hpow : 2 ≤ (2:ℕ)^r := by
    cases r with
    | zero => omega
    | succ j =>
      rw [pow_succ]
      have : 0 < (2:ℕ)^j := by positivity
      omega
  have hfour : 4 ≤ 2^r*M := Nat.mul_le_mul hpow hMtwo
  have hgain : 3*(2^r*M) ≤ 4*F := by
    simpa only [mul_assoc] using large_split_factors_product_lower P r hr hcard
      (fun p hp => (hspec p hp).2.2.1)
  have hcredit : 2^r*M ≤ 2*H := by
    dsimp only [H]
    omega
  have hH : 0 < H := by omega
  have hFbound : F ≤ (2*Q)^r := by
    calc
      F ≤ ∏ _p ∈ P, (2*Q) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hh : p ≤ Q := (hspec p hp).2.2.2
        omega
      _ = (2*Q)^r := by rw [Finset.prod_const,hcard]
  refine ⟨H,hH,(Nat.sub_le F 1).trans hFbound,?_⟩
  intro n hn
  let T := (n/H).sqrt+1
  have hcap := interpolation_color_card_upper H n T hH hn rfl
  have hlarge := interpolation_color_card_lower H n T hH rfl
  have hsmall : n/H ≤ T^2 := (Nat.lt_succ_sqrt' (n/H)).le
  have hcut : 2*M*T^2 ≤ 16*n/2^r := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^r)).mpr
    calc
      (2*M*T^2)*2^r = 2*(2^r*M)*T^2 := by ring
      _ ≤ 2*(2*H)*T^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcredit)
      _ = 4*(H*T^2) := by ring
      _ ≤ 4*(4*n) := Nat.mul_le_mul_left 4 hcap
      _ = 16*n := by ring
  obtain ⟨A,B,hA,hB,hd,hk⟩ := exists_splitPrimeProduct_plane_colors P M T rfl hP
  have hnA : n ≤ A.card := by rw [hA]; exact hlarge
  have hnB : n/H ≤ B.card := hB.symm ▸ hsmall
  have hmono : representedNatUpTo (2*M*T^2) ⊆ representedNatUpTo (16*n/2^r) := by
    intro s hs
    obtain ⟨hs₁,hs₂⟩ := mem_representedNatUpTo.mp hs
    exact mem_representedNatUpTo.mpr ⟨hs₁.trans hcut,hs₂⟩
  have hmin := unequalCrossMinimum_le_of_large_masks hnA hnB hd
  obtain ⟨U,V,hu,hv,huv,hcount⟩ := unequalCrossMinimum_attained n (n/H)
  exact ⟨U,V,hu,hv,huv,hcount.trans_le (hmin.trans (hk.trans (Finset.card_le_card hmono)))⟩

end Fleet661

namespace Fleet661

/-- Elementary exponential cap for the height in the bounded split-prime family. -/
theorem primorial_split_height_le_two_pow (r : ℕ) (hr : 0 < r) :
    (2 * (((4^(2*r))*r)^2+1))^r ≤ 2^(10*r^2) := by
  have hrp : 2*r ≤ (2:ℕ)^r := by
    cases r with
    | zero => omega
    | succ j =>
      have hj : j < (2:ℕ)^j := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
  let t : ℕ := 4^(2*r)*r
  have ht : 0 < t := Nat.mul_pos (by positivity) hr
  have hbase : 2*(t^2+1) ≤ (2*t)^2 := by
    have hts : 0 < t^2 := by positivity
    calc
      2*(t^2+1) ≤ 2*(t^2+t^2) := Nat.mul_le_mul_left 2 (Nat.add_le_add_left hts (t^2))
      _ = (2*t)^2 := by ring
  have hsize : 2*t ≤ (2:ℕ)^(5*r) := by
    calc
      2*t = 4^(2*r)*(2*r) := by dsimp [t]; ring
      _ ≤ 4^(2*r)*2^r := Nat.mul_le_mul_left _ hrp
      _ = 2^(5*r) := by
        rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
        congr 1
        omega
  have hsq := Nat.pow_le_pow_left hsize 2
  calc
    (2*(t^2+1))^r ≤ (((2:ℕ)^(5*r))^2)^r := Nat.pow_le_pow_left (hbase.trans hsq) r
    _ = 2^(10*r^2) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring

/-- Explicit imbalance and palette cutoffs with no remaining existential
arithmetic parameter. The larger color has exactly n points. -/
theorem explicit_two_power_imbalance_planar_masks (r n : ℕ) (hr : 0 < r)
    (hn : (2^(10*r^2) : ℕ)^2 ≤ n) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n ∧ B.card = n/(2^(10*r^2)) ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (16*n/2^r)).card := by
  classical
  obtain ⟨H,hH,hHb,hconfig⟩ := bounded_split_family_planar_masks r hr
  have hh := hHb.trans (primorial_split_height_le_two_pow r hr)
  obtain ⟨A,B,ha,hb,hd,hk⟩ := hconfig n ((Nat.pow_le_pow_left hh 2).trans hn)
  have hs : n/2^(10*r^2) ≤ B.card := (Nat.div_le_div_left hh hH).trans hb.ge
  have hmin := unequalCrossMinimum_le_of_large_masks ha.ge hs hd
  obtain ⟨U,V,hu,hv,huv,hcount⟩ := unequalCrossMinimum_attained n (n/2^(10*r^2))
  exact ⟨U,V,hu,hv,huv,hcount.trans_le (hmin.trans hk)⟩

end Fleet661

namespace Fleet661

open Filter Asymptotics

/-- Uniformity in r and n for the explicit unequal planar masks, in the
classical analytic scale of the larger population. -/
theorem unequalCrossMinimum_uniform_two_power_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ r n : ℕ, 0 < r → N ≤ n →
      (2^(10*r^2) : ℕ)^2 ≤ n →
      (unequalCrossMinimum n (n/2^(10*r^2)) : ℝ) ≤
        (C/(2:ℝ)^r) * ((n:ℝ)/Real.sqrt (Real.log (n:ℝ))) := by
  classical
  obtain ⟨C₀,hC₀,hbound⟩ := representedNatUpTo_card_isBigO.exists_nonneg
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hbound.bound
  let C : ℝ := 32*(C₀+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,max 4 (N₀^2),?_⟩
  intro r n hr hN hpower
  let q : ℕ := 2^r
  let Y : ℕ := 16*n/q
  have hq : 0 < q := by dsimp [q]; positivity
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hN
  have hN0sq : N₀^2 ≤ n := (le_max_right _ _).trans hN
  have hrex : r ≤ 10*r^2 := by
    calc
      r = r*1 := (mul_one r).symm
      _ ≤ r*r := Nat.mul_le_mul_left r (show 1 ≤ r from hr)
      _ = r^2 := (pow_two r).symm
      _ ≤ 10*r^2 := by omega
  have hqp : q ≤ 2^(10*r^2) := Nat.pow_le_pow_right (by decide : 0 < 2) hrex
  have hq2 : q^2 ≤ n := (Nat.pow_le_pow_left hqp 2).trans hpower
  have hqn : q ≤ n := by
    calc
      q = q*1 := (mul_one q).symm
      _ ≤ q*q := Nat.mul_le_mul_left q (show 1 ≤ q from hq)
      _ = q^2 := (pow_two q).symm
      _ ≤ n := hq2
  have hqY : q ≤ Y := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      q*q = q^2 := (pow_two q).symm
      _ ≤ n := hq2
      _ ≤ 16*n := by omega
  have hsplit : q*Y + 16*n%q = 16*n := Nat.div_add_mod (16*n) q
  have hrem := Nat.mod_lt (16*n) hq
  have hnprod : n ≤ q*Y := by omega
  have hYprod : q*Y ≤ 16*n := by omega
  have hnY : n ≤ Y^2 := hnprod.trans (by
    simpa only [pow_two] using Nat.mul_le_mul_right Y hqY)
  have hY0 : N₀ ≤ Y := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hN0sq.trans hnY)
  have hY2 : 2 ≤ Y := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((show (2:ℕ)^2 ≤ n from hn4).trans hnY)
  have hnroot : 0 < Real.sqrt (Real.log (n:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hYroot : 0 < Real.sqrt (Real.log (Y:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < Y from hY2)))
  have hlogs := sqrt_log_le_two_mul_sqrt_log_of_le_sq n Y (by omega) hnY
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hYreal : (q:ℝ)*(Y:ℝ) ≤ 8*(2:ℝ)*(n:ℝ) := by
    calc
      (q:ℝ)*(Y:ℝ) ≤ 16*(n:ℝ) := by exact_mod_cast hYprod
      _ = _ := by ring
  have hbudget : 16*(C₀+1)*2 ≤ (C/(q:ℝ))*(q:ℝ) := by
    rw [div_mul_cancel₀ _ hqr.ne']
    dsimp [C]
    linarith
  have hanalytic : ((representedNatUpTo Y).card : ℝ) ≤
      C₀*((Y:ℝ)/Real.sqrt (Real.log (Y:ℝ))) := by
    have hh := hN₀ Y hY0
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg Y) hYroot.le)] using hh
  obtain ⟨A,B,ha,hb,hd,hk⟩ := explicit_two_power_imbalance_planar_masks r n hr hpower
  have hmin := (unequalCrossMinimum_le_of_large_masks ha.ge hb.ge hd).trans hk
  have hminR : (unequalCrossMinimum n (n/2^(10*r^2)) : ℝ) ≤
      ((representedNatUpTo Y).card : ℝ) := by exact_mod_cast hmin
  have hgain := unequal_palette_interpolation_real hC₀ (div_pos hC hqr) hqr
    (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n) (Nat.cast_nonneg Y)
    hnroot hYroot hlogs hYreal hbudget
  have hcast : (q : ℝ) = (2:ℝ)^r := by simp [q]
  rw [← hcast]
  exact hminR.trans (hanalytic.trans hgain)

end Fleet661

namespace Fleet661

/-- Optimize the explicit construction over the imbalance allowed by the
actual two populations. The exponent is a natural-number square root of a
base-two logarithm, so its cutoff has no real rounding convention. -/
theorem unequalCrossMinimum_discrete_imbalance_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < m →
      1024 ≤ min (n/m) n.sqrt →
      (unequalCrossMinimum n m : ℝ) ≤
        (C/(2:ℝ)^(Nat.sqrt (Nat.log 2 (min (n/m) n.sqrt)/10))) *
          ((n:ℝ)/Real.sqrt (Real.log (n:ℝ))) := by
  obtain ⟨C,hC,N,hbound⟩ := unequalCrossMinimum_uniform_two_power_rate
  refine ⟨C,hC,N,?_⟩
  intro n m hn hm hh
  let H := min (n/m) n.sqrt
  let r := Nat.sqrt (Nat.log 2 H/10)
  have hH : 1024 ≤ H := hh
  have hH0 : H ≠ 0 := by omega
  have hlog : 10 ≤ Nat.log 2 H :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^10 ≤ H from hH)
  have hdiv : 1 ≤ Nat.log 2 H/10 := by omega
  have hr : 0 < r := Nat.sqrt_pos.mpr hdiv
  have hrsq : r^2 ≤ Nat.log 2 H/10 := Nat.sqrt_le' _
  have hmul := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp hrsq
  have hpow : 2^(10*r^2) ≤ H := Nat.pow_le_of_le_log hH0 (by omega)
  have hx : 2^(10*r^2) ≤ n.sqrt := hpow.trans (min_le_right _ _)
  have hsize : (2^(10*r^2) : ℕ)^2 ≤ n :=
    (Nat.pow_le_pow_left hx 2).trans (Nat.sqrt_le' n)
  have hy : 2^(10*r^2) ≤ n/m := hpow.trans (min_le_left _ _)
  have htrim : m ≤ n/2^(10*r^2) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^(10*r^2))).mpr
    calc
      m*2^(10*r^2) = 2^(10*r^2)*m := Nat.mul_comm _ _
      _ ≤ n := (Nat.le_div_iff_mul_le hm).mp hy
  obtain ⟨A,B,hA,hB,hAB,hD⟩ :=
    unequalCrossMinimum_attained n (n/2^(10*r^2))
  have hmin : unequalCrossMinimum n m ≤ unequalCrossMinimum n (n/2^(10*r^2)) :=
    (unequalCrossMinimum_le_of_large_masks hA.ge (htrim.trans hB.ge) hAB).trans_eq hD
  have hreal : (unequalCrossMinimum n m : ℝ) ≤
      (unequalCrossMinimum n (n/2^(10*r^2)) : ℝ) := by exact_mod_cast hmin
  exact hreal.trans (hbound r n hr hn hsize)

end Fleet661

namespace Fleet661

/-- A sparse finite witness whose complete cross norms use three separated
split-prime blocks, without a common rational prime divisor. -/
def threeBlockSixA : Finset (ℤ × ℤ) :=
  {(1,13), (1,15), (3,13), (12,2), (12,4), (10,4)}

def threeBlockSixB : Finset (ℤ × ℤ) :=
  {(0,3), (13,14), (2,3), (2,5), (11,12), (11,14)}

theorem threeBlockSix_certificate :
    threeBlockSixA.card = 6 ∧ threeBlockSixB.card = 6 ∧
    Disjoint threeBlockSixA threeBlockSixB ∧
    integerCrossPalette threeBlockSixA threeBlockSixB = {65,101,109,145} := by
  decide

theorem threeBlockSix_actual_count :
    (Erdos661.crossDistanceSet (threeBlockSixA.image integerPlanePoint)
      (threeBlockSixB.image integerPlanePoint)).card = 4 := by
  rw [integer_crossDistanceSet_card, threeBlockSix_certificate.2.2.2]
  decide

theorem minimalCrossDistances_6_le_4 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 6 ≤ 4 := by
  obtain ⟨ha,hb,hab,hs⟩ := threeBlockSix_certificate
  have h := minimalCrossDistances_le_integerCrossPalette 6 threeBlockSixA threeBlockSixB
    ha.ge hb.ge hab
  rw [hs] at h
  exact h.trans (by decide)

end Fleet661

namespace Fleet661

/-- Exact square expansion for two residue occupancy vectors. -/
theorem collision_occupancy_square_identity {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) :
    (∑ i ∈ s, (a i - b i)^2) =
      (∑ i ∈ s, (a i)^2) + (∑ i ∈ s, (b i)^2) -
        2 * (∑ i ∈ s, a i * b i) := by
  calc
    _ = ∑ i ∈ s, ((a i)^2 + (b i)^2 - 2 * (a i * b i)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Each local cross collision can be clipped above a baseline before summing
the budget. The hypotheses are the separate internal occupancy lower bounds. -/
theorem collision_occupancy_clipped_bound {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (c : ℝ)
    (ha : c ≤ ∑ i ∈ s, (a i)^2) (hb : c ≤ ∑ i ∈ s, (b i)^2) :
    2 * max 0 ((∑ i ∈ s, a i * b i) - c) ≤
      (∑ i ∈ s, (a i)^2) + (∑ i ∈ s, (b i)^2) - 2*c := by
  have hnon : 0 ≤ ∑ i ∈ s, (a i - b i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i - b i))
  rw [collision_occupancy_square_identity] at hnon
  by_cases h : 0 ≤ (∑ i ∈ s, a i * b i) - c
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left (le_of_not_ge h)]
    linarith

/-- The clipped excess bound sums over any weighted family of partitions. -/
theorem weighted_collision_occupancy_clipped_bound {ι κ : Type*}
    (P : Finset κ) (s : κ → Finset ι) (a b : κ → ι → ℝ) (c w : κ → ℝ)
    (ha : ∀ j ∈ P, c j ≤ ∑ i ∈ s j, (a j i)^2)
    (hb : ∀ j ∈ P, c j ≤ ∑ i ∈ s j, (b j i)^2)
    (hw : ∀ j ∈ P, 0 ≤ w j) :
    (∑ j ∈ P, w j * (2 * max 0 ((∑ i ∈ s j, a j i * b j i) - c j))) ≤
      ∑ j ∈ P, w j * ((∑ i ∈ s j, (a j i)^2) +
        (∑ i ∈ s j, (b j i)^2) - 2*c j) := by
  exact Finset.sum_le_sum (fun j hj =>
    mul_le_mul_of_nonneg_left
      (collision_occupancy_clipped_bound (s j) (a j) (b j) (c j)
        (ha j hj) (hb j hj)) (hw j hj))

/-- Two antipodal masks found in the exact radius-28 two-block search. -/
def twoHitSixA : Finset (ℤ × ℤ) :=
  {(1,-11), (0,12), (23,13), (-22,-12), (24,-10), (-23,11)}

def twoHitSixB : Finset (ℤ × ℤ) :=
  {(11,24), (-10,-23), (12,1), (-11,0), (13,-22), (-12,23)}

theorem twoHitSix_certificate :
    twoHitSixA.card = 6 ∧ twoHitSixB.card = 6 ∧
    Disjoint twoHitSixA twoHitSixB ∧
    integerCrossPalette twoHitSixA twoHitSixB = {265,1325,2385} := by
  decide

theorem twoHitSix_actual_count :
    (Erdos661.crossDistanceSet (twoHitSixA.image integerPlanePoint)
      (twoHitSixB.image integerPlanePoint)).card = 3 := by
  rw [integer_crossDistanceSet_card, twoHitSix_certificate.2.2.2]
  decide

theorem minimalCrossDistances_6_le_3 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 6 ≤ 3 := by
  obtain ⟨ha,hb,hab,hs⟩ := twoHitSix_certificate
  have h := minimalCrossDistances_le_integerCrossPalette 6 twoHitSixA twoHitSixB
    ha.ge hb.ge hab
  rw [hs] at h
  exact h.trans (by decide)

end Fleet661

namespace Fleet661

/-- A primitive two-block witness from the square search. -/
def sparseTwoHitFourA : Finset (ℤ × ℤ) :=
  {(0,2), (1,1), (29,31), (30,30)}

def sparseTwoHitFourB : Finset (ℤ × ℤ) :=
  {(7,24), (8,23), (22,9), (23,8)}

theorem sparseTwoHitFour_certificate :
    sparseTwoHitFourA.card = 4 ∧ sparseTwoHitFourB.card = 4 ∧
    Disjoint sparseTwoHitFourA sparseTwoHitFourB ∧
    integerCrossPalette sparseTwoHitFourA sparseTwoHitFourB = {505,533,565} := by
  decide

theorem sparseTwoHitFour_actual_count :
    (Erdos661.crossDistanceSet (sparseTwoHitFourA.image integerPlanePoint)
      (sparseTwoHitFourB.image integerPlanePoint)).card = 3 := by
  rw [integer_crossDistanceSet_card, sparseTwoHitFour_certificate.2.2.2]
  decide

theorem sparseTwoHitFour_primitive :
    Nat.gcd 505 (Nat.gcd 533 565) = 1 := by
  decide

/-- An odd-population witness from the nonsymmetric square search. -/
def sparseTwoHitFiveA : Finset (ℤ × ℤ) :=
  {(0,16), (4,4), (4,28), (16,16), (20,16)}

def sparseTwoHitFiveB : Finset (ℤ × ℤ) :=
  {(23,0), (23,32), (27,0), (27,32), (32,5)}

theorem sparseTwoHitFive_certificate :
    sparseTwoHitFiveA.card = 5 ∧ sparseTwoHitFiveB.card = 5 ∧
    Disjoint sparseTwoHitFiveA sparseTwoHitFiveB ∧
    integerCrossPalette sparseTwoHitFiveA sparseTwoHitFiveB =
      {265,305,377,545,785,985,1145,1313} := by
  decide

theorem sparseTwoHitFive_actual_count :
    (Erdos661.crossDistanceSet (sparseTwoHitFiveA.image integerPlanePoint)
      (sparseTwoHitFiveB.image integerPlanePoint)).card = 8 := by
  rw [integer_crossDistanceSet_card, sparseTwoHitFive_certificate.2.2.2]
  decide

end Fleet661

namespace Fleet661

/-- The shell description tests all mixed pairs, not just a set of candidate
norms of isolated points. -/
theorem integerCrossPalette_subset_iff_difference_shell
    (A B : Finset (ℤ × ℤ)) (S : Finset ℤ) :
    integerCrossPalette A B ⊆ S ↔
      ∀ a ∈ A, ∀ b ∈ B,
        integerSquaredDelta (a.1-b.1, a.2-b.2) (0,0) ∈ S := by
  constructor
  · intro h a ha b hb
    have hm : integerSquaredDelta a b ∈ integerCrossPalette A B :=
      Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
    simpa [integerSquaredDelta] using h hm
  · intro h t ht
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    simpa [integerSquaredDelta] using h a ha b hb

/-- Pinning one point constrains all opposite points to one translated shell. -/
theorem integer_anchored_opposite_shell
    (A B : Finset (ℤ × ℤ)) (S : Finset ℤ) (c : ℤ × ℤ)
    (hc : c ∈ A) (h : integerCrossPalette A B ⊆ S) :
    ∀ b ∈ B, integerSquaredDelta (b.1-c.1, b.2-c.2) (0,0) ∈ S := by
  intro b hb
  have heq : integerSquaredDelta (b.1-c.1, b.2-c.2) (0,0) =
      integerSquaredDelta (c.1-b.1, c.2-b.2) (0,0) := by
    simp only [integerSquaredDelta]
    ring
  rw [heq]
  exact (integerCrossPalette_subset_iff_difference_shell A B S).mp h c hc b hb

/-- Translation preserves the full integer palette. -/
theorem integerCrossPalette_translate_sub
    (A B : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    integerCrossPalette (A.image fun a => (a.1-c.1,a.2-c.2))
      (B.image fun b => (b.1-c.1,b.2-c.2)) = integerCrossPalette A B := by
  have heq (a b : ℤ × ℤ) :
      integerSquaredDelta (a.1-c.1,a.2-c.2) (b.1-c.1,b.2-c.2) =
        integerSquaredDelta a b := by
    simp only [integerSquaredDelta]
    ring
  ext t
  constructor
  · intro ht
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [heq]
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
  · intro ht
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image.mpr ⟨((a.1-c.1,a.2-c.2),(b.1-c.1,b.2-c.2)),
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,
        Finset.mem_image_of_mem _ hb⟩, heq a b⟩

/-- A primitive five-value extension of the six-point four-value seed. -/
def anchoredSixA : Finset (ℤ × ℤ) :=
  {(0,0), (-13,-9), (-11,-11), (-11,-9), (-11,-7), (-9,-9)}

def anchoredSixB : Finset (ℤ × ℤ) :=
  {(-21,-8), (-12,-19), (-12,1), (-10,1), (-1,-10), (-1,-8)}

theorem anchoredSix_certificate :
    anchoredSixA.card = 6 ∧ anchoredSixB.card = 6 ∧
    Disjoint anchoredSixA anchoredSixB ∧
    integerCrossPalette anchoredSixA anchoredSixB = {65,101,109,145,505} := by
  decide

theorem anchoredSix_actual_count :
    (Erdos661.crossDistanceSet (anchoredSixA.image integerPlanePoint)
      (anchoredSixB.image integerPlanePoint)).card = 5 := by
  rw [integer_crossDistanceSet_card, anchoredSix_certificate.2.2.2]
  decide

end Fleet661

open Finset

namespace Fleet661

theorem affineOuterDet (x y u v t : ℝ) :
    ((1-t)*x^2+t*u^2)*((1-t)*y^2+t*v^2) -
      ((1-t)*x*y+t*u*v)^2 = t*(1-t)*(x*v-y*u)^2 := by
  ring

theorem affineOuterLine_rankOne (x y u v t : ℝ)
    (hcross : x*v-y*u ≠ 0)
    (h : ((1-t)*x^2+t*u^2)*((1-t)*y^2+t*v^2) -
      ((1-t)*x*y+t*u*v)^2 = 0) : t = 0 ∨ t = 1 := by
  rw [affineOuterDet] at h
  rcases mul_eq_zero.mp h with h' | h'
  · rcases mul_eq_zero.mp h' with ht | ht
    · exact Or.inl ht
    · exact Or.inr (by linarith)
  · exact False.elim ((pow_ne_zero 2 hcross) h')

theorem affineGram_two_collision_relations
    (p q r u v w a b c : ℝ)
    (h1 : p*a+q*b+r*c = 0) (h2 : u*a+v*b+w*c = 0) :
    (p*v-q*u)*a = (q*w-r*v)*c ∧
    (p*v-q*u)*b = (r*u-p*w)*c := by
  constructor
  · linear_combination v*h1-q*h2
  · linear_combination p*h2-u*h1

def eisensteinSquaredDelta (p q : ℤ × ℤ) : ℤ :=
  (p.1-q.1)^2+(p.1-q.1)*(p.2-q.2)+(p.2-q.2)^2

def eisensteinCrossPalette (A B : Finset (ℤ × ℤ)) : Finset ℤ :=
  (A ×ˢ B).image fun p => eisensteinSquaredDelta p.1 p.2

def eisensteinTwelveA : Finset (ℤ × ℤ) :=
  {(0,0),(1,-2),(1,1),(2,-1),(2,2),(3,-3),(3,0),(4,-2),(4,1),(5,-4),(5,-1),(6,-3)}

def eisensteinTwelveB : Finset (ℤ × ℤ) :=
  {(1,-1),(1,0),(2,-2),(2,0),(2,1),(3,-2),(3,-1),(3,1),(4,-3),(4,-1),(4,0),(5,-3)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem eisensteinTwelve_certificate :
    eisensteinTwelveA.card = 12 ∧ eisensteinTwelveB.card = 12 ∧
    Disjoint eisensteinTwelveA eisensteinTwelveB ∧
    eisensteinCrossPalette eisensteinTwelveA eisensteinTwelveB = {1,4,7,13,16,19} := by
  decide

end Fleet661

namespace Fleet661

theorem relativeGram_translate_difference (a b c x y u v t s : ℝ) :
    (a*(x+t)^2+2*b*(x+t)*(y+s)+c*(y+s)^2) -
      (a*(u+t)^2+2*b*(u+t)*(v+s)+c*(v+s)^2) =
      a*(x^2-u^2)+2*b*(x*y-u*v)+c*(y^2-v^2)+
        2*(a*t+b*s)*(x-u)+2*(b*t+c*s)*(y-v) := by
  ring

theorem relativeTranslation_two_collision_lines (a b c d e f x y : ℝ)
    (h1 : a*x+b*y = c) (h2 : d*x+e*y = f) :
    (a*e-b*d)*x = c*e-b*f ∧ (a*e-b*d)*y = a*f-d*c := by
  constructor
  · linear_combination e*h1-b*h2
  · linear_combination a*h2-d*h1

theorem circle_quadratic_parameter_clear (a b c d e f s : ℝ) :
    a*(1-s^2)^2+2*b*(1-s^2)*(2*s)+c*(2*s)^2+
      2*d*(1-s^2)*(1+s^2)+2*e*(2*s)*(1+s^2)+f*(1+s^2)^2 =
    (a-2*d+f)*s^4+(-4*b+4*e)*s^3+(-2*a+4*c+2*f)*s^2+
      (4*b+4*e)*s+(a+2*d+f) := by
  ring

theorem circle_quadratic_zero_coefficients (a b c d e f : ℝ)
    (h4 : a-2*d+f = 0) (h3 : -4*b+4*e = 0)
    (h2 : -2*a+4*c+2*f = 0) (h1 : 4*b+4*e = 0)
    (h0 : a+2*d+f = 0) :
    b = 0 ∧ c = a ∧ d = 0 ∧ e = 0 ∧ f = -a := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

def shiftedTwelveSquareA : Finset (ℤ × ℤ) :=
  eisensteinTwelveA.image fun p => (2*p.1+1, 2*p.2+1)

def shiftedTwelveSquareB : Finset (ℤ × ℤ) :=
  eisensteinTwelveB.image fun p => (2*p.1, 2*p.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem shiftedTwelveSquare_certificate :
    shiftedTwelveSquareA.card = 12 ∧ shiftedTwelveSquareB.card = 12 ∧
    Disjoint shiftedTwelveSquareA shiftedTwelveSquareB ∧
    integerCrossPalette shiftedTwelveSquareA shiftedTwelveSquareB =
      {2,10,26,34,50,58,74,82,98,106,130,146} := by
  decide

theorem shiftedTwelveSquare_actual_count :
    (Erdos661.crossDistanceSet (shiftedTwelveSquareA.image integerPlanePoint)
      (shiftedTwelveSquareB.image integerPlanePoint)).card = 12 := by
  rw [integer_crossDistanceSet_card, shiftedTwelveSquare_certificate.2.2.2]
  decide

noncomputable def eisensteinPlanePoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ)+(p.2 : ℝ)/2, Real.sqrt 3*(p.2 : ℝ)/2]

theorem eisensteinPlanePoint_injective : Function.Injective eisensteinPlanePoint := by
  intro p q h
  have hx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  have hy := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
  change (p.1 : ℝ)+(p.2 : ℝ)/2 = (q.1 : ℝ)+(q.2 : ℝ)/2 at hx
  change Real.sqrt 3*(p.2 : ℝ)/2 = Real.sqrt 3*(q.2 : ℝ)/2 at hy
  have hmul : Real.sqrt 3*((p.2 : ℝ)-(q.2 : ℝ)) = 0 := by
    linear_combination 2*hy
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hy' : (p.2 : ℝ) = (q.2 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs)
  have hx' : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast hx') (by exact_mod_cast hy')

lemma eisensteinPlanePoint_dist_sq (p q : ℤ × ℤ) :
    dist (eisensteinPlanePoint p) (eisensteinPlanePoint q) ^ 2 =
      (eisensteinSquaredDelta p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist ((p.1 : ℝ)+(p.2 : ℝ)/2) ((q.1 : ℝ)+(q.2 : ℝ)/2) ^ 2 +
    dist (Real.sqrt 3*(p.2 : ℝ)/2) (Real.sqrt 3*(q.2 : ℝ)/2) ^ 2 =
      (eisensteinSquaredDelta p q : ℝ)
  simp only [Real.dist_eq, sq_abs, eisensteinSquaredDelta, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_sub]
  have hs : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((p.2 : ℝ)-(q.2 : ℝ))^2/4*hs

theorem eisenstein_crossDistanceSet_eq (A B : Finset (ℤ × ℤ)) :
    Erdos661.crossDistanceSet (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint) =
      (eisensteinCrossPalette A B).image (fun t : ℤ => Real.sqrt (t : ℝ)) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_image.mpr
    refine ⟨eisensteinSquaredDelta p q, Finset.mem_image.mpr
      ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, rfl⟩, ?_⟩
    rw [← eisensteinPlanePoint_dist_sq, Real.sqrt_sq (dist_nonneg : 0 ≤
      dist (eisensteinPlanePoint p) (eisensteinPlanePoint q))]
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    apply Finset.mem_image.mpr
    refine ⟨(eisensteinPlanePoint p, eisensteinPlanePoint q), Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩, ?_⟩
    change dist (eisensteinPlanePoint p) (eisensteinPlanePoint q) =
      Real.sqrt (eisensteinSquaredDelta p q : ℝ)
    rw [← eisensteinPlanePoint_dist_sq, Real.sqrt_sq (dist_nonneg : 0 ≤
      dist (eisensteinPlanePoint p) (eisensteinPlanePoint q))]

theorem eisenstein_crossDistanceSet_card (A B : Finset (ℤ × ℤ)) :
    (Erdos661.crossDistanceSet (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint)).card =
      (eisensteinCrossPalette A B).card := by
  classical
  rw [eisenstein_crossDistanceSet_eq]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hn (t : ℤ) (ht : t ∈ eisensteinCrossPalette A B) : 0 ≤ (t : ℝ) := by
    obtain ⟨⟨p, q⟩, _, rfl⟩ := Finset.mem_image.mp ht
    change 0 ≤ (eisensteinSquaredDelta p q : ℝ)
    rw [← eisensteinPlanePoint_dist_sq]
    positivity
  have hxy := congrArg (fun z : ℝ => z ^ 2) he
  change Real.sqrt (x : ℝ) ^ 2 = Real.sqrt (y : ℝ) ^ 2 at hxy
  rw [Real.sq_sqrt (hn x hx), Real.sq_sqrt (hn y hy)] at hxy
  exact_mod_cast hxy

/-- Feed any exact integer cross-palette certificate into the canonical plane minimum. -/
theorem minimalCrossDistances_le_eisensteinCrossPalette
    (n : ℕ) (A B : Finset (ℤ × ℤ)) (ha : n ≤ A.card) (hb : n ≤ B.card)
    (hab : Disjoint A B) :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n ≤
      (eisensteinCrossPalette A B).card := by
  classical
  have hab' : Disjoint (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hz'
    have hqp := eisensteinPlanePoint_injective he
    exact Finset.disjoint_left.mp hab hp (hqp ▸ hq)
  have h := minimalCrossDistances_le_of_large_disjoint n
    (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint)
    (by simpa only [Finset.card_image_of_injective _ eisensteinPlanePoint_injective] using ha)
    (by simpa only [Finset.card_image_of_injective _ eisensteinPlanePoint_injective] using hb) hab'
  rwa [eisenstein_crossDistanceSet_card] at h

theorem minimalCrossDistances_12_le_eisenstein :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 12 ≤ 6 := by
  obtain ⟨ha, hb, hab, hpal⟩ := eisensteinTwelve_certificate
  have h := minimalCrossDistances_le_eisensteinCrossPalette 12
    eisensteinTwelveA eisensteinTwelveB ha.ge hb.ge hab
  rw [hpal] at h
  exact h.trans (by decide)

end Fleet661


namespace Fleet661

/-- A pin with fewer than half as many squared values as points has a
three-element equal-value fiber. -/
theorem exists_three_in_image_fiber_of_two_mul_card_lt
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β)
    (h : 2 * (S.image f).card < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a = f b ∧ f a = f c := by
  by_contra hnone
  have hbound : S.card ≤ 2 * (S.image f).card := by
    refine Finset.card_le_mul_card_image S 2 ?_
    intro r hr
    obtain ⟨a, ha, har⟩ := Finset.mem_image.mp hr
    by_cases hex : ∃ b ∈ S.filter (fun z => f z = r), b ≠ a
    · obtain ⟨b, hb, hba⟩ := hex
      have hbs := (Finset.mem_filter.mp hb).1
      have hbr := (Finset.mem_filter.mp hb).2
      have hsub : S.filter (fun z => f z = r) ⊆ ({a,b} : Finset α) := by
        intro c hc
        by_cases hca : c = a
        · simp [hca]
        by_cases hcb : c = b
        · simp [hcb]
        exact False.elim (hnone ⟨a, ha, b, hbs, c, (Finset.mem_filter.mp hc).1,
          hba.symm, (fun he => hca he.symm), (fun he => hcb he.symm), har.trans hbr.symm,
          har.trans (Finset.mem_filter.mp hc).2.symm⟩)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : S.filter (fun z => f z = r) ⊆ ({a} : Finset α) := by
        intro c hc
        simp only [Finset.mem_singleton]
        by_contra hca
        exact hex ⟨c,hc,hca⟩
      exact (Finset.card_le_card hsub).trans (by simp)
  exact (not_lt_of_ge hbound) h

/-- Nonzero differences from a common point on a circle cannot be parallel
unless their endpoints coincide. -/
theorem circle_three_differences_det_ne
    (u v s t x y : ℝ)
    (hu : u^2+v^2 = 2*(x*u+y*v))
    (hs : s^2+t^2 = 2*(x*s+y*t))
    (hU : 0 < u^2+v^2) (hV : 0 < s^2+t^2)
    (hUV : 0 < (u-s)^2+(v-t)^2) :
    u*t-v*s ≠ 0 := by
  intro hd
  have hx : (u^2+v^2)*s = (s^2+t^2)*u := by
    linear_combination s*hu-u*hs-2*y*hd
  have hy : (u^2+v^2)*t = (s^2+t^2)*v := by
    linear_combination t*hu-v*hs+2*x*hd
  have h1 : (u^2+v^2)*(u*s+v*t-(s^2+t^2)) = 0 := by
    linear_combination u*hx+v*hy
  have h2 : (s^2+t^2)*(u*s+v*t-(u^2+v^2)) = 0 := by
    linear_combination -s*hx-t*hy
  have h1' := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hU)
  have h2' := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hV)
  nlinarith only [h1', h2', hUV]

theorem real_pair_delta_square_pos (a b : ℝ × ℝ) (h : a ≠ b) :
    0 < (b.1-a.1)^2+(b.2-a.2)^2 := by
  by_cases hx : b.1 = a.1
  · have hy : b.2 ≠ a.2 := by
      intro he
      exact h (Prod.ext hx.symm he.symm)
    have hp : 0 < (b.2-a.2)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    nlinarith only [hp, sq_nonneg (b.1-a.1)]
  · have hp : 0 < (b.1-a.1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    nlinarith only [hp, sq_nonneg (b.2-a.2)]

/-- This is the geometry needed for a fixed-color search over all real pins,
not only pins in a prescribed lattice or spectrum. -/
theorem fixed_real_color_small_pin_noncollinear_triple
    (A : Finset (ℝ × ℝ)) (x y : ℝ)
    (h : 2*(A.image (fun a => (a.1-x)^2+(a.2-y)^2)).card < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      (a.1-x)^2+(a.2-y)^2 = (b.1-x)^2+(b.2-y)^2 ∧
      (a.1-x)^2+(a.2-y)^2 = (c.1-x)^2+(c.2-y)^2 ∧
      (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) ≠ 0 := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hd1,hd2⟩ :=
    exists_three_in_image_fiber_of_two_mul_card_lt A
      (fun a => (a.1-x)^2+(a.2-y)^2) h
  refine ⟨a,ha,b,hb,c,hc,hd1,hd2,?_⟩
  apply circle_three_differences_det_ne
    (b.1-a.1) (b.2-a.2) (c.1-a.1) (c.2-a.2) (x-a.1) (y-a.2)
  · linear_combination -hd1
  · linear_combination -hd2
  · exact real_pair_delta_square_pos a b hab
  · exact real_pair_delta_square_pos a c hac
  · have hp := real_pair_delta_square_pos b c hbc
    nlinarith only [hp]

/-- Exact Cramer numerators, without division or an assumption on a
computational representation of the center. -/
theorem circle_three_center_cramer
    (u v s t x y : ℝ)
    (hu : u^2+v^2 = 2*(x*u+y*v))
    (hs : s^2+t^2 = 2*(x*s+y*t)) :
    2*(u*t-v*s)*x = (u^2+v^2)*t-v*(s^2+t^2) ∧
    2*(u*t-v*s)*y = u*(s^2+t^2)-(u^2+v^2)*s := by
  constructor
  · linear_combination -t*hu+v*hs
  · linear_combination s*hu-u*hs

/-- Different local occupancy baselines are allowed for the two colors. -/
theorem collision_occupancy_two_baselines
    {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (ca cb : ℝ)
    (ha : ca ≤ ∑ i ∈ S, (a i)^2)
    (hb : cb ≤ ∑ i ∈ S, (b i)^2) :
    2*max 0 ((∑ i ∈ S, a i*b i)-(ca+cb)/2) ≤
      (∑ i ∈ S, (a i)^2)+(∑ i ∈ S, (b i)^2)-ca-cb := by
  have hs : 0 ≤ ∑ i ∈ S, (a i-b i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i-b i))
  rw [collision_occupancy_square_identity] at hs
  by_cases h : 0 ≤ (∑ i ∈ S, a i*b i)-(ca+cb)/2
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left (le_of_not_ge h)]
    linarith

end Fleet661


namespace Fleet661

/-- A pair of additive masks with no common nonzero difference has unique
ordered cross-difference representations. -/
theorem crossSub_injOn_of_no_nonzero_common_delta
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B,
      a - a' = b - b' → a = a') :
    Set.InjOn (fun z : G × G => z.1 - z.2)
      (↑(A ×ˢ B) : Set (G × G)) := by
  intro x hx y hy he
  change x.1 - x.2 = y.1 - y.2 at he
  have hx' := Finset.mem_product.mp (Finset.mem_coe.mp hx)
  have hy' := Finset.mem_product.mp (Finset.mem_coe.mp hy)
  have hd : x.1 - y.1 = x.2 - y.2 := by
    calc
      x.1 - y.1 = (x.1 - x.2) - (y.1 - y.2) + (x.2 - y.2) := by abel
      _ = x.2 - y.2 := by rw [he, sub_self, zero_add]
  have ha : x.1 = y.1 := h x.1 hx'.1 y.1 hy'.1 x.2 hx'.2 y.2 hy'.2 hd
  have hb : x.2 = y.2 := sub_eq_zero.mp (by rw [← hd, ha, sub_self])
  exact Prod.ext ha hb

end Fleet661


namespace Fleet661

/-- Any two strict-majority tags from the same prime alphabet intersect. -/
theorem majority_tag_intersects
    {α : Type*} [DecidableEq α] (S A B : Finset α)
    (hA : A ⊆ S) (hB : B ⊆ S) (h : S.card < A.card + B.card) :
    ∃ i, i ∈ A ∧ i ∈ B := by
  by_contra hn
  have hd : Disjoint A B := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact hn ⟨a, ha, hb⟩)
  have hc := Finset.card_le_card (Finset.union_subset hA hB)
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

/-- In the injective packing regime the complete vector palette contains
one different vector for each ordered pair. -/
theorem crossSub_card_eq_mul_of_no_nonzero_common_delta
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B,
      a - a' = b - b' → a = a') :
    ((A ×ˢ B).image (fun z : G × G => z.1-z.2)).card = A.card*B.card := by
  rw [Finset.card_image_of_injOn (crossSub_injOn_of_no_nonzero_common_delta A B h),
    Finset.card_product]

/-- The algebraic step from a representation cap and a scalar second moment
to an actual palette lower bound. The analytic second moment is separate. -/
theorem palette_second_moment_algebra
    (P R S k M : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hpair : P ≤ R*S) (hCS : S^2 ≤ k*M) :
    P^2 ≤ R^2*k*M := by
  have hRS : 0 ≤ R*S := mul_nonneg hR hS
  have hsq : P^2 ≤ (R*S)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpair) (add_nonneg hRS hP)]
  calc
    P^2 ≤ (R*S)^2 := hsq
    _ = R^2*S^2 := by ring
    _ ≤ R^2*(k*M) := mul_le_mul_of_nonneg_left hCS (sq_nonneg R)
    _ = R^2*k*M := by ring

end Fleet661

namespace Fleet661

/-- The numerical far-pair bound: a selected mass of actual ordered pairs,
a tag-multiplicity cap and a norm-representation cap bound the palette. -/
theorem far_pair_palette_algebra
    (P H R M K : ℝ) (hpos : 0 < H * R * M)
    (h : P ≤ K * (H * R * M)) :
    P / (H * R * M) ≤ K := by
  exact (div_le_iff₀ hpos).2 h

/-- A separated-point packing cap can be clipped to a linear function
of the squared radius-to-spacing ratio. -/
theorem far_pair_packing_square_cap (x : ℝ) :
    (1 + x)^2 ≤ 2 + 2*x^2 := by
  nlinarith [sq_nonneg (x-1)]

end Fleet661

namespace Fleet661

/-- The weighted two-term inequality underlying adaptive overlap budgets. -/
theorem overlap_weighted_two_term (c x y : ℝ) (hc : 0 ≤ c) :
    2 * (c * (x * y)) ≤ c * x^2 + c * y^2 := by
  nlinarith only [mul_nonneg hc (sq_nonneg (x-y))]

/-- A symmetric nonnegative matrix quadratic form is bounded by its
weighted row sums. This is the finite algebra, not a norm moment estimate. -/
theorem overlap_symmetric_row_sum_bound {ι : Type*} (S : Finset ι)
    (c : ι → ι → ℝ) (x : ι → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ c i j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, c i j = c j i) :
    (∑ i ∈ S, ∑ j ∈ S, c i j * (x i * x j)) ≤
      ∑ i ∈ S, (∑ j ∈ S, c i j) * (x i)^2 := by
  have hsum :
      (∑ i ∈ S, ∑ j ∈ S, 2 * (c i j * (x i * x j))) ≤
        ∑ i ∈ S, ∑ j ∈ S, (c i j * (x i)^2 + c i j * (x j)^2) :=
    Finset.sum_le_sum fun i hi =>
      Finset.sum_le_sum fun j hj => overlap_weighted_two_term _ _ _ (hn i hi j hj)
  have hl :
      (∑ i ∈ S, ∑ j ∈ S, 2 * (c i j * (x i * x j))) =
        2 * (∑ i ∈ S, ∑ j ∈ S, c i j * (x i * x j)) := by
    simp only [Finset.mul_sum]
  have h1 :
      (∑ i ∈ S, ∑ j ∈ S, c i j * (x i)^2) =
        ∑ i ∈ S, (∑ j ∈ S, c i j) * (x i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
  have h2 :
      (∑ i ∈ S, ∑ j ∈ S, c i j * (x j)^2) =
        ∑ i ∈ S, (∑ j ∈ S, c i j) * (x i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  rw [hl] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  rw [h1, h2] at hsum
  linarith

end Fleet661

namespace Fleet661

/-- Two equal affine residues force the difference to vanish modulo the modulus. -/
theorem affine_residue_difference (p a b r : ℤ) (ha : a % p = r) (hb : b % p = r) :
    (a - b) % p = 0 := by
  rw [Int.sub_emod, ha, hb, sub_self, Int.zero_emod]

/-- The norm factorization at an isotropic residue. -/
theorem affine_split_norm_factor (x y r : ℤ) :
    x^2 + y^2 = (x+r*y)*(x-r*y) + (r^2+1)*y^2 := by ring

end Fleet661

namespace Fleet661

/-- At a nonzero common split residue, equality of norms determines the conjugate residue. -/
theorem split_norm_conjugate_cancel {F : Type*} [Field F]
    (x y u v r d : F) (hr : r ^ 2 = -1)
    (hxy : x + r*y = d) (huv : u + r*v = d) (hd : d ≠ 0)
    (hn : x^2+y^2 = u^2+v^2) :
    x-r*y = u-r*v := by
  have h1 : (x+r*y)*(x-r*y) = x^2+y^2 := by
    calc
      _ = x^2-r^2*y^2 := by ring
      _ = _ := by rw [hr]; ring
  have h2 : (u+r*v)*(u-r*v) = u^2+v^2 := by
    calc
      _ = u^2-r^2*v^2 := by ring
      _ = _ := by rw [hr]; ring
  rw [hxy] at h1
  rw [huv] at h2
  exact mul_left_cancel₀ hd (h1.trans (hn.trans h2.symm))

/-- Equal split and conjugate residues determine both coordinates in odd characteristic. -/
theorem split_two_residues_injective {F : Type*} [Field F]
    (x y u v r : F) (h2 : (2 : F) ≠ 0) (hr : r ≠ 0)
    (hplus : x+r*y = u+r*v) (hminus : x-r*y = u-r*v) :
    x = u ∧ y = v := by
  have hx : (2 : F)*x = 2*u := by linear_combination hplus + hminus
  have hy : (2 : F)*(r*y) = 2*(r*v) := by linear_combination hplus - hminus
  exact ⟨mul_left_cancel₀ h2 hx, mul_left_cancel₀ hr (mul_left_cancel₀ h2 hy)⟩

/-- Both coordinates divisible by p imply squared norm divisible by p squared. -/
theorem square_divisor_from_coordinate_witnesses (p x y a b : ℤ)
    (hx : x = p*a) (hy : y = p*b) :
    p^2 ∣ x^2+y^2 := by
  refine ⟨a^2+b^2, ?_⟩
  rw [hx, hy]
  ring

end Fleet661

namespace Fleet661

/-- The square of the conjugate split coordinate is determined by the norm
when the square of the first split coordinate is one. -/
theorem binary_split_conjugate_square {F : Type*} [Field F]
    (a b c d : F) (ha : a^2 = 1) (hc : c^2 = 1)
    (hn : a*b = c*d) : b^2 = d^2 := by
  calc
    b^2 = a^2*b^2 := by rw [ha, one_mul]
    _ = (a*b)^2 := by ring
    _ = (c*d)^2 := by rw [hn]
    _ = c^2*d^2 := by ring
    _ = d^2 := by rw [hc, one_mul]

/-- Product of the two squared chord lengths is bounded by four times
the squared common squared norm. -/
theorem equal_norm_chord_product_bound (x y u v t : ℝ)
    (h1 : x^2+y^2 = t) (h2 : u^2+v^2 = t) :
    ((x-u)^2+(y-v)^2)*((x+u)^2+(y+v)^2) ≤ 4*t^2 := by
  have hsum : (x-u)^2+(y-v)^2+((x+u)^2+(y+v)^2) = 4*t := by
    nlinarith [h1,h2]
  have hsq := sq_nonneg (((x-u)^2+(y-v)^2)-((x+u)^2+(y+v)^2))
  have hsum2 : ((x-u)^2+(y-v)^2+((x+u)^2+(y+v)^2))^2 = (4*t)^2 := by rw [hsum]
  nlinarith [hsq,hsum2]

/-- Norm multiplicativity for the difference of complex squares, written
as a real polynomial identity. -/
theorem square_difference_norm_identity (x y u v : ℝ) :
    ((x^2-y^2)-(u^2-v^2))^2+(2*x*y-2*u*v)^2 =
      ((x-u)^2+(y-v)^2)*((x+u)^2+(y+v)^2) := by ring

end Fleet661

namespace Fleet661

/-- Symmetric difference product for three supports is submultiplicative
at each individual prime slot, in exponent form. -/
theorem support_bit_triangle (a b c : Bool) :
    (if a = c then (0 : ℕ) else 1) ≤
      (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> decide

/-- A small nonnegative divisible integer is zero. Used with a squared
Gaussian gap and a squared retained ideal norm. -/
theorem small_nat_dvd_eq_zero (m n : ℕ) (h : m ∣ n) (hlt : n < m) :
    n = 0 := by
  by_contra hn
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)

end Fleet661


namespace Fleet661

/-- A primitive cubic-root difference has constant sixth power.
The assumption is polynomial, so this also holds in finite fields. -/
theorem cube_root_difference_pow_six {R : Type*} [CommRing R]
    (w : R) (h : w ^ 2 + w + 1 = 0) :
    (1 - w) ^ 6 = -27 := by
  have h2 : (1 - w) ^ 2 = -3 * w := by linear_combination h
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * h
  calc
    (1 - w) ^ 6 = ((1 - w) ^ 2) ^ 3 := by ring
    _ = (-3 * w) ^ 3 := by rw [h2]
    _ = -27 * w ^ 3 := by ring
    _ = -27 := by rw [h3, mul_one]

/-- Equal products and equal nonzero sixth powers in one factor
force equality of the sixth powers in the complementary factor. -/
theorem complementary_pow_six_eq {K : Type*} [Field K]
    (a b c d : K) (h : a * b = c * d)
    (hpow : a ^ 6 = c ^ 6) (ha : a ≠ 0) :
    b ^ 6 = d ^ 6 := by
  have hp : a ^ 6 * b ^ 6 = a ^ 6 * d ^ 6 := by
    calc
      a ^ 6 * b ^ 6 = (a * b) ^ 6 := by ring
      _ = (c * d) ^ 6 := by rw [h]
      _ = c ^ 6 * d ^ 6 := by ring
      _ = a ^ 6 * d ^ 6 := by rw [hpow]
  exact mul_left_cancel₀ (pow_ne_zero 6 ha) hp

end Fleet661


namespace Fleet661

theorem common_gcd_reduced_norm_bound (t T g Q D C : ℕ)
    (ht : t = T * g) (hQ : Q = C * D) (hg : C ≤ g) :
    T * Q ≤ t * D := by
  rw [ht, hQ]
  calc
    T * (C * D) = (T * C) * D := by ring
    _ ≤ (T * g) * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left T hg)

theorem reduced_norm_cubed_collision (P Q U T t D : ℕ)
    (hU : U ≤ Q)
    (hP : P ≤ 2 * T ^ 3 * U) (hT : T * Q ≤ t * D) :
    P * Q ^ 2 ≤ 2 * t ^ 3 * D ^ 3 := by
  have hpow : (T * Q) ^ 3 ≤ (t * D) ^ 3 := by gcongr
  have h1 : P * Q ^ 2 ≤ (2 * T ^ 3 * U) * Q ^ 2 := Nat.mul_le_mul_right _ hP
  have h2 : (2 * T ^ 3 * U) * Q ^ 2 ≤ (2 * T ^ 3 * Q) * Q ^ 2 := by gcongr
  calc
    P * Q ^ 2 ≤ (2 * T ^ 3 * U) * Q ^ 2 := h1
    _ ≤ (2 * T ^ 3 * Q) * Q ^ 2 := h2
    _ = 2 * (T * Q) ^ 3 := by ring
    _ ≤ 2 * (t * D) ^ 3 := Nat.mul_le_mul_left 2 hpow
    _ = 2 * t ^ 3 * D ^ 3 := by ring

end Fleet661


namespace Fleet661

theorem dot_det_square_identity (a b c d : ℤ) :
    (a*c+b*d)^2 + (a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring

theorem phase_gap_sum_bound (T u s r k l : ℤ)
    (hs : 1 ≤ k) (hr : 1 ≤ l)
    (h1 : T-u = s^2*k) (h2 : T+u = r^2*l) :
    s^2+r^2 ≤ 2*T := by
  have h3 : s^2 ≤ s^2*k := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs)]
  have h4 : r^2 ≤ r^2*l := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr)]
  linarith

end Fleet661


namespace Fleet661

-- Polynomial core of real inversion, independent of division and nonzero hypotheses.
theorem inversion_difference_numerator_norm (x y u v : ℝ) :
    ((u^2 + v^2)*x - (x^2 + y^2)*u)^2 +
      ((u^2 + v^2)*y - (x^2 + y^2)*v)^2 =
    (x^2 + y^2)*(u^2 + v^2)*((x-u)^2 + (y-v)^2) := by
  ring

-- The reciprocal-center bisector after clearing both positive radial denominators.
theorem reciprocal_center_bisector_polynomial (x y u v X Y : ℝ) :
    (x^2+y^2)*(u^2+v^2) *
      ((X^2+Y^2) - (X^2+Y^2)) +
      (u^2+v^2) * (1-2*(X*x+Y*y)) -
      (x^2+y^2) * (1-2*(X*u+Y*v)) =
    (u^2+v^2)-(x^2+y^2) -
      2*(X*(x*(u^2+v^2)-u*(x^2+y^2)) +
         Y*(y*(u^2+v^2)-v*(x^2+y^2))) := by
  ring

-- Cramer's rule numerator identity used in exact candidate enumeration.
theorem mobius_cramer_first (a b c d e f : ℝ) :
    a*(e*d-b*f)+b*(a*f-e*c) = e*(a*d-b*c) := by
  ring

theorem mobius_cramer_second (a b c d e f : ℝ) :
    c*(e*d-b*f)+d*(a*f-e*c) = f*(a*d-b*c) := by
  ring

end Fleet661


namespace Fleet661
open scoped BigOperators

-- The homogeneous radical-line elimination used in the exact search.
theorem apollonius_radical_line (a b c d e f g h x y : ℝ)
    (ha : a*(x^2+y^2)+b*x+c*y+d=0)
    (he : e*(x^2+y^2)+f*x+g*y+h=0) :
    (e*b-a*f)*x+(e*c-a*g)*y+(e*d-a*h)=0 := by
  linear_combination e * ha - a * he

-- Coordinates from the center/projection formula are on the radical line.
theorem apollonius_project_line (q b c l m k z : ℝ) :
    let S := l^2+m^2
    let E := 2*q*k-l*b-m*c
    l*(-b*S-l*E+m*z)+m*(-c*S-m*E-l*z)+k*(2*q*S)=0 := by
  dsimp
  ring

-- The discriminant identity verifies the exact quadratic intersection formula.
theorem apollonius_project_circle (q b c d l m k z : ℝ) :
    let S := l^2+m^2
    let E := 2*q*k-l*b-m*c
    let X := -b*S-l*E+m*z
    let Y := -c*S-m*E-l*z
    let H := 2*q*S
    q*(X^2+Y^2)+b*X*H+c*Y*H+d*H^2 =
      q*S*(z^2-((b^2+c^2-4*q*d)*S-E^2)) := by
  dsimp
  ring

-- Twice the unordered collision count is at least twice occupancy minus two.
theorem apollonius_bin_count (m : ℕ) :
    2*m ≤ 2 + m*(m-1) := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => decide
    | succ m =>
      simp only [Nat.succ_sub_one]
      nlinarith [Nat.zero_le m, Nat.zero_le (m*m)]

theorem apollonius_bin_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    2*(∑ i ∈ s, f i) ≤ 2*s.card + ∑ i ∈ s, f i*(f i-1) := by
  classical
  calc
    2*(∑ i ∈ s, f i) = ∑ i ∈ s, 2*f i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (2+f i*(f i-1)) :=
      Finset.sum_le_sum fun i _ => apollonius_bin_count (f i)
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

end Fleet661


namespace Fleet661

/-- Local split-coordinate intersection when neither coordinate agrees. -/
theorem split_common_neighbor_two_points {F : Type*} (x y u v s t : F)
    (hx : x ≠ u) (hy : y ≠ v) :
    ((s = x ∨ t = y) ∧ (s = u ∨ t = v)) ↔
      ((s = x ∧ t = v) ∨ (s = u ∧ t = y)) := by
  constructor
  · rintro ⟨hs | ht, hu | hv⟩
    · exact False.elim (hx (hs.symm.trans hu))
    · exact Or.inl ⟨hs, hv⟩
    · exact Or.inr ⟨hu, ht⟩
    · exact False.elim (hy (ht.symm.trans hv))
  · rintro (⟨hs, hv⟩ | ⟨hu, ht⟩)
    · exact ⟨Or.inl hs, Or.inr hv⟩
    · exact ⟨Or.inr ht, Or.inl hu⟩

/-- When exactly one split coordinate agrees, the intersection is its line. -/
theorem split_common_neighbor_shared_line {F : Type*} (x y v s t : F)
    (hy : y ≠ v) :
    ((s = x ∨ t = y) ∧ (s = x ∨ t = v)) ↔ s = x := by
  constructor
  · rintro ⟨hs | ht, hu | hv⟩
    · exact hs
    · exact hs
    · exact hu
    · exact False.elim (hy (ht.symm.trans hv))
  · intro hs
    exact ⟨Or.inl hs, Or.inl hs⟩

/-- Elementary squared packing simplification used in the common-neighbor estimate. -/
theorem wedge_packing_square_bound (R q : ℝ) :
    (1 + 2*R*q)^2 ≤ 2 + 8*R^2*q^2 := by
  nlinarith only [sq_nonneg (1-2*R*q)]

end Fleet661

namespace Fleet661

/-- Algebraic Cauchy-to-wedge step for a incomplete coverage graph. -/
theorem partial_cover_wedge_lower (E S n G : ℝ)
    (hn : 0 < n) (hG : 0 < G) (hE : 0 ≤ E)
    (hsize : 2*n*G ≤ E) (hCS : E^2 ≤ n*G*S) :
    E ≤ S-E := by
  have h₁ : (n*G)*(2*E) ≤ E*E := by
    calc
      (n*G)*(2*E) = (2*n*G)*E := by ring
      _ ≤ E*E := mul_le_mul_of_nonneg_right hsize hE
  have h₂ : (n*G)*(2*E) ≤ (n*G)*S :=
    h₁.trans (by simpa only [pow_two] using hCS)
  have h₃ : 2*E ≤ S := by
    by_contra! hbad
    exact (not_lt_of_ge h₂) (mul_lt_mul_of_pos_left hbad (mul_pos hn hG))
  linarith

/-- Scaling the incomplete cover bound into the cubic-density form. -/
theorem partial_cover_cubic_density (η n L C : ℝ)
    (hη : 0 ≤ η) (h : η^2*n/4 ≤ L*C)
    (hC : η*C ≤ C) (hL : 0 ≤ L) :
    η^3*n ≤ 4*L*C := by
  calc
    η^3*n = 4*η*(η^2*n/4) := by ring
    _ ≤ 4*η*(L*C) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4*L*(η*C) := by ring
    _ ≤ 4*L*C := mul_le_mul_of_nonneg_left hC (by positivity)

end Fleet661

namespace Fleet661
open scoped BigOperators

/-- Exact diagonal correction for a split-prime block. Here a p is the reciprocal
of a prime, and g p is 1 or p according to its occurrence in a displacement norm.
The identity is valid without those additional restrictions. -/
theorem factored_block_local_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a g : ι → ℝ) :
    (∑ p ∈ s, ∑ q ∈ s,
      if p = q then 2*g p*(a p)^2 else 4*a p*a q) =
      4*(∑ p ∈ s, a p)^2 - 2*(∑ p ∈ s, (a p)^2) +
        2*(∑ p ∈ s, (g p-1)*(a p)^2) := by
  classical
  have hrow (p : ι) (hp : p ∈ s) :
      (∑ q ∈ s, if p = q then 2*g p*(a p)^2 else 4*a p*a q) =
        4*a p*(∑ q ∈ s, a q) + (2*g p-4)*(a p)^2 := by
    calc
      _ = ∑ q ∈ s, (4*a p*a q +
          if q = p then (2*g p-4)*(a p)^2 else 0) := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases he : q = p
        · subst q
          simp; ring
        · have he' : p ≠ q := Ne.symm he
          simp [he, he']
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [hp]
  have hc :
      (∑ p ∈ s, (2*g p-4)*(a p)^2) =
        -2*(∑ p ∈ s, (a p)^2) +
          2*(∑ p ∈ s, (g p-1)*(a p)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  calc
    _ = ∑ p ∈ s, (4*a p*(∑ q ∈ s, a q) +
          (2*g p-4)*(a p)^2) :=
      Finset.sum_congr rfl hrow
    _ = (∑ p ∈ s, 4*a p)*(∑ q ∈ s, a q) +
          ∑ p ∈ s, (2*g p-4)*(a p)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by
      rw [← Finset.mul_sum, hc]
      ring

/-- Pairwise divisor product budget after expansion of the square. -/
theorem factored_block_budget_mono (S0 S1 M0 M1 R : ℝ)
    (h0 : S0 ≤ M0) (h1 : S1 ≤ M1) :
    2*S0 + 8*R^2*S1 ≤ 2*M0 + 8*R^2*M1 := by
  exact add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num))
    (mul_le_mul_of_nonneg_left h1 (by positivity))

end Fleet661

namespace Fleet661

/-- The algebraic distinct-slot term, expressed as a sum over repeated-slot
partitions after the combinatorial decomposition. -/
theorem triple_distinct_slot_rearrangement (W V U D : ℝ)
    (h : W^3 = D + 3*(W*V-U) + U) :
    D = W^3-3*W*V+2*U := by
  linarith

/-- Final arithmetic of the spatial triple lower bound, after convexity and
group counting have been established. -/
theorem triple_spatial_group_budget (eta n g m C : ℝ)
    (hn : 0 < n) (hg : 0 < g) (hm : 0 < m)
    (hc : 0 ≤ C)
    (hgm : g*m ≤ 2*n)
    (h : eta^3*n^3 ≤ 8*(g*m)^2*C) :
    eta^3*n ≤ 32*C := by
  have hs : (g*m)^2 ≤ (2*n)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hgm) (show 0 ≤ 2*n+g*m by positivity)]
  have hh : eta^3*n^3 ≤ 32*C*n^2 := by
    calc
      _ ≤ 8*(g*m)^2*C := h
      _ ≤ 8*(2*n)^2*C := by gcongr
      _ = _ := by ring
  have hpos : 0 < n^2 := by positivity
  by_contra! hbad
  have hz := mul_lt_mul_of_pos_right hbad hpos
  nlinarith only [hh, hz]

end Fleet661

namespace Fleet661

/-- Complementary binary labels agree in exactly one designated slot. -/
theorem complementary_slot_exact_one (a b : Bool) :
    (a = b ∧ a ≠ !b) ∨ (a ≠ b ∧ a = !b) := by
  cases a <;> cases b <;> decide

/-- Two integer difference labels recover both original labels. -/
theorem complementary_slot_integer_syndrome_injective
    (a b c d : ℤ) (h₁ : a-b = c-d) (h₂ : a+b-1 = c+d-1) :
    a = c ∧ b = d := by
  constructor <;> omega

end Fleet661

namespace Fleet661

/-- Two-slot affine expansion over a common characteristic-zero label field. -/
theorem cover_two_slot_expansion (x y a b : ℚ) :
    (x-a)*(y-b) = x*y-b*x-a*y+a*b := by ring

/-- Equality in a slot is equivalent to the zero two-slot product. -/
theorem cover_two_slot_zero_iff (x y a b : ℚ) :
    (x-a)*(y-b) = 0 ↔ x=a ∨ y=b := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Fleet661

namespace Fleet661

/-- The complementary-pair support-template sum bound. -/
theorem support_template_weight_sum_bound
    (t H L M a b k : ℝ) (hHL : L ≤ H) (ha : a ≤ 1) (hb : 0 ≤ b) :
    (t+a*H+b*L+k*M)+(t+(1-b)*H+(1-a)*L+(4-k)*M)
      ≤ 2*(t+H+2*M) := by
  have h := mul_nonneg (sub_nonneg.mpr hHL) (show 0 ≤ 1-a+b by linarith)
  nlinarith only [h]

/-- Product-density bound from a sum bound. -/
theorem support_template_weight_product_bound
    (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u+v ≤ 2*w) : u*v ≤ w^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*w+(u+v) by linarith)
  nlinarith only [h, sq_nonneg (u-v)]

end Fleet661

namespace Fleet661

/-- A binary tuple not equal to the complement of the other tuple agrees somewhere. -/
theorem binary_tag_cross_agree {ι : Type*} (a b : ι → Bool)
    (h : a ≠ fun i => !(b i)) : ∃ i, a i = b i := by
  classical
  by_contra hn
  apply h
  funext i
  have hne : a i ≠ b i := by
    intro he
    exact hn ⟨i, he⟩
  cases ha : a i <;> cases hb : b i <;> simp_all

/-- Two edges with distinct forced values in the same slot rule out a common template. -/
theorem forced_slot_no_common_template {ι α : Type*}
    (s : ι) (a b c d : ι → α)
    (hne : a s ≠ c s)
    (h₁ : ∀ i, a i = b i → i = s)
    (h₂ : ∀ i, c i = d i → i = s) :
    ¬ ∃ t : ι → α,
      (∃ i, a i = t i ∧ b i = t i) ∧
      (∃ j, c j = t j ∧ d j = t j) := by
  rintro ⟨t, ⟨i, ha, hb⟩, ⟨j, hc, hd⟩⟩
  have hi := h₁ i (ha.trans hb.symm)
  have hj := h₂ j (hc.trans hd.symm)
  subst i
  subst j
  exact hne (ha.trans hc.symm)

end Fleet661

namespace Fleet661

/-- Three slots: agreement with both incompatible tails forces the two diagonal tails. -/
theorem three_slot_diagonal {α β : Type*} (y₀ y₁ y : α) (z₀ z₁ z : β)
    (hy : y₀ ≠ y₁) (hz : z₀ ≠ z₁)
    (h₁ : y = y₀ ∨ z = z₁) (h₂ : y = y₁ ∨ z = z₀) :
    (y = y₀ ∧ z = z₀) ∨ (y = y₁ ∧ z = z₁) := by
  rcases h₁ with h | h <;> rcases h₂ with k | k
  · exact (hy (h.symm.trans k)).elim
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr ⟨k, h⟩
  · exact (hz (k.symm.trans h)).elim

/-- Opposite tails can intersect only at the common first coordinate. -/
theorem three_slot_opposite_tails {α β γ : Type*}
    (x x' : α) (y₀ y₁ : β) (z₀ z₁ : γ)
    (hy : y₀ ≠ y₁) (hz : z₀ ≠ z₁)
    (h : x = x' ∨ y₀ = y₁ ∨ z₁ = z₀) : x = x' := by
  rcases h with h | h | h
  · exact h
  · exact (hy h).elim
  · exact (hz h.symm).elim

end Fleet661

namespace Fleet661

/-- A common neighbor of two fully different three-slot words matches distinct slots. -/
theorem endpoint_line_neighborhood {α β γ : Type*}
    (a₀ a₁ x : α) (b₀ b₁ y : β) (c₀ c₁ z : γ)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) (hc : c₀ ≠ c₁) :
    ((x = a₀ ∨ y = b₀ ∨ z = c₀) ∧ (x = a₁ ∨ y = b₁ ∨ z = c₁)) ↔
    ((x = a₀ ∧ y = b₁) ∨ (x = a₀ ∧ z = c₁) ∨
     (y = b₀ ∧ x = a₁) ∨ (y = b₀ ∧ z = c₁) ∨
     (z = c₀ ∧ x = a₁) ∨ (z = c₀ ∧ y = b₁)) := by
  constructor
  · rintro ⟨h | h | h, k | k | k⟩
    · exact (ha (h.symm.trans k)).elim
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr (Or.inl ⟨h, k⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
    · exact (hb (h.symm.trans k)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, k⟩))))
    · exact (hc (h.symm.trans k)).elim
  · tauto

/-- Inclusion-exclusion for the six lines. -/
theorem endpoint_line_count (a b c : ℤ) :
    a*b*c - 2*(a-1)*(b-1)*(c-1) + (a-2)*(b-2)*(c-2) = 2*(a+b+c)-6 := by
  ring

end Fleet661


namespace Fleet661

-- Elementary fragments of the complementary radial proof; staged, not compiled.
theorem complement_norm_difference (b c T V Ti Vi : ℤ) :
    (b*T-c*V)*(b*Ti)+c*V*(b*Ti-c*Vi) = b^2*T*Ti-c^2*V*Vi := by
  ring

theorem complement_same_slot_requires_equal (x y w v alpha beta : ℤ)
    (hab : alpha ≠ beta)
    (hw : x ≠ y → w = min x y)
    (hv : x ≠ y → v = min x y)
    (h : v = w+beta-alpha) : x = y := by
  by_contra hn
  have h1 := hw hn
  have h2 := hv hn
  omega

theorem complement_opposite_slot_exclusion (x w v e alpha beta : ℤ)
    (hx : v = x) (hw : x ≤ w) (ha : alpha < e) (hb : 0 ≤ beta)
    (h : v = e+w+beta-alpha) : False := by
  omega


theorem complement_collision_identity (a b c t : ℝ)
    (h : 2*a*(b-c*t) = b^2-c^2) :
    (a-b)^2 = a^2+c^2-2*a*c*t := by
  nlinarith only [h]

theorem complement_energy_half (n K : ℝ) (hn : 0 < n)
    (hK : 0 ≤ K) (h : n^2 ≤ K*(2*n-1)) : n < 2*K := by
  by_contra hnK
  have hle : 2*K ≤ n := le_of_not_gt hnK
  have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hn)
  have hk : 0 < K := by
    by_contra hk
    have hz : K = 0 := le_antisymm (le_of_not_gt hk) hK
    rw [hz, zero_mul] at h
    have hn2 : 0 < n^2 := by positivity
    linarith only [h, hn2]
  nlinarith only [h, hm, hk]

end Fleet661


namespace Fleet661

theorem line_translation_norm_expansion (ux uy dx dy t : ℤ) :
    (t*ux+dx)^2+(t*uy+dy)^2 =
      (ux^2+uy^2)*t^2+2*(ux*dx+uy*dy)*t+(dx^2+dy^2) := by
  ring

theorem line_translation_elimination (a b c db dc t : ℤ) :
    4*db^2*(a*t^2+2*b*t+c) -
      (2*db*t+dc)*(2*a*db*t+4*b*db-a*dc) =
        a*dc^2-4*b*db*dc+4*c*db^2 := by
  ring

theorem line_translation_elimination_norm (ux uy dx dy db dc : ℤ) :
    (ux^2+uy^2)*dc^2-4*(ux*dx+uy*dy)*db*dc+4*(dx^2+dy^2)*db^2 =
      (2*db*dx-dc*ux)^2+(2*db*dy-dc*uy)^2 := by
  ring

theorem line_translation_gap (b B c C t : ℤ)
    (ht : 0 < t) (hgap : |c-C| < 2*t)
    (heq : 2*b*t+c = 2*B*t+C) : b = B := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : b+1 ≤ B := by omega
    have hm := mul_le_mul_of_nonneg_right hb (le_of_lt ht)
    have hc := (abs_lt.mp hgap).2
    nlinarith only [hm, hc, heq]
  · have hb : B+1 ≤ b := by omega
    have hm := mul_le_mul_of_nonneg_right hb (le_of_lt ht)
    have hc := (abs_lt.mp hgap).1
    nlinarith only [hm, hc, heq]

end Fleet661

namespace Fleet661

theorem complement_bisector_identity_replay (ax ay bx byCoord cx cy : ℝ) :
    (ax-bx)^2+(ay-byCoord)^2-((ax-cx)^2+(ay-cy)^2) =
      bx^2+byCoord^2-cx^2-cy^2-2*(ax*(bx-cx)+ay*(byCoord-cy)) := by
  ring

end Fleet661


namespace Fleet661

open scoped BigOperators

/-- Binary coarsening of a pair of probability histograms. -/
theorem affine_histogram_binary_bound (x y : ℝ)
    (hx : 1/2 ≤ x) (hy : y ≤ 1/2) :
    x*y+(1-x)*(1-y) ≤ 1/2 := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith only [h]

/-- A diagonal agreement bounded by a binary coarsening forces the common mode. -/
theorem affine_histogram_common_mode (x y E : ℝ)
    (hx : 1/2 < x) (hE : 1/2 < E)
    (h : E ≤ x*y+(1-x)*(1-y)) : 1/2 < y := by
  by_contra hy
  have hb := affine_histogram_binary_bound x y hx.le (le_of_not_gt hy)
  linarith only [h, hE, hb]

/-- Rearranged algebraic packing bound for a high-mass affine cell. -/
theorem affine_histogram_packing (m r : ℝ)
    (hr : 0 ≤ r)
    (h : m^2 ≤ (1+2*r)^2) : m ≤ 1+2*r := by
  by_contra hn
  have ht : 1+2*r < m := lt_of_not_ge hn
  have hp : 0 < m+(1+2*r) := by linarith
  have hmul := mul_pos (sub_pos.mpr ht) hp
  nlinarith only [hmul, h]

/-- Coarsening an actual finite diagonal agreement to a single residue versus its complement. -/
theorem affine_histogram_coarsening {α : Type*} (s : Finset α)
    (x y : α → ℝ) (r : α) (hr : r ∈ s)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hxs : ∑ i ∈ s, x i = 1) (hys : ∑ i ∈ s, y i = 1) :
    (∑ i ∈ s, x i * y i) ≤ x r * y r + (1-x r)*(1-y r) := by
  classical
  have hxe : (∑ i ∈ s.erase r, x i) = 1-x r := by
    have ht := Finset.sum_erase_add s x hr
    linarith only [ht, hxs]
  have hye : (∑ i ∈ s.erase r, y i) = 1-y r := by
    have ht := Finset.sum_erase_add s y hr
    linarith only [ht, hys]
  have ht : (∑ i ∈ s.erase r, x i*y i) ≤ (1-x r)*(1-y r) := by
    calc
      (∑ i ∈ s.erase r, x i*y i) ≤
          ∑ i ∈ s.erase r, x i*(∑ j ∈ s.erase r, y j) := by
        apply Finset.sum_le_sum
        intro i hi
        have hle : y i ≤ ∑ j ∈ s.erase r, y j :=
          Finset.single_le_sum (fun j hj => hy j (Finset.mem_erase.mp hj).2) hi
        exact mul_le_mul_of_nonneg_left hle (hx i (Finset.mem_erase.mp hi).2)
      _ = (1-x r)*(1-y r) := by rw [← Finset.sum_mul, hxe, hye]
  have hsplit := Finset.sum_erase_add s (fun i => x i*y i) hr
  linarith only [hsplit, ht]

/-- Above one half, the maximal x-residue has mass at least the agreement on both sides. -/
theorem affine_histogram_concentration {α : Type*} (s : Finset α)
    (x y : α → ℝ) (r : α) (hr : r ∈ s)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hxs : ∑ i ∈ s, x i = 1) (hys : ∑ i ∈ s, y i = 1)
    (hmax : ∀ i ∈ s, x i ≤ x r)
    (hE : 1/2 < ∑ i ∈ s, x i*y i) :
    (∑ i ∈ s, x i*y i) ≤ x r ∧ (∑ i ∈ s, x i*y i) ≤ y r := by
  classical
  have hEx : (∑ i ∈ s, x i*y i) ≤ x r := by
    calc
      (∑ i ∈ s, x i*y i) ≤ ∑ i ∈ s, x r*y i := by
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmax i hi) (hy i hi)
      _ = x r := by rw [← Finset.mul_sum, hys, mul_one]
  have hxr : 1/2 < x r := lt_of_lt_of_le hE hEx
  have hyr : 1/2 < y r :=
    affine_histogram_common_mode (x r) (y r) _ hxr hE
      (affine_histogram_coarsening s x y r hr hx hy hxs hys)
  have hmaxY : ∀ i ∈ s, y i ≤ y r := by
    intro i hi
    by_cases he : i = r
    · subst i
      exact le_rfl
    · have hie : i ∈ s.erase r := Finset.mem_erase.mpr ⟨he, hi⟩
      have hle : y i ≤ ∑ j ∈ s.erase r, y j :=
        Finset.single_le_sum (fun j hj => hy j (Finset.mem_erase.mp hj).2) hie
      have hsplit := Finset.sum_erase_add s y hr
      linarith only [hle, hsplit, hys, hyr]
  refine ⟨hEx, ?_⟩
  calc
    (∑ i ∈ s, x i*y i) ≤ ∑ i ∈ s, x i*y r := by
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmaxY i hi) (hx i hi)
    _ = y r := by rw [← Finset.sum_mul, hxs, one_mul]

end Fleet661

namespace Fleet661

/-- Composition of distinct index reflections is a nonzero translation. -/
theorem shared_fold_reflection_comp (s u j : ℤ) :
    u - (s-j) = j+(u-s) := by
  ring

/-- An index cannot have the same reflected partner for different pin indices. -/
theorem shared_fold_pair_unique (s u j k : ℤ)
    (hs : j+k=s) (hu : j+k=u) : s=u := by
  omega

/-- Two congruent pin positions force divisibility of the index difference. -/
theorem shared_fold_pin_spacing (P D C s u : ℤ)
    (hs : P ∣ C+D*s) (hu : P ∣ C+D*u) : P ∣ D*(s-u) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hu
  refine ⟨a-b, ?_⟩
  linear_combination ha - hb

/-- Bezout cancellation turns a spacing constraint into a pin-index congruence. -/
theorem shared_fold_unit_spacing (P D s u a b : ℤ)
    (hab : a*D+b*P=1) (h : P ∣ D*(s-u)) : P ∣ s-u := by
  obtain ⟨k, hk⟩ := h
  refine ⟨a*k+b*(s-u), ?_⟩
  linear_combination a*hk - (s-u)*hab

end Fleet661


namespace Fleet661

/-- The primitive rational rotation recurrence in integer coordinates. -/
theorem nonparallel_rotation_recurrence (q a b x y u v z : ℤ)
    (hq : q ≠ 0) (hnorm : a*a+b*b=q*q)
    (h1 : q*u=a*x-b*y) (h2 : q*v=b*x+a*y)
    (h3 : q*z=a*u-b*v) :
    q*(x+z)=2*a*u := by
  have h : q*(q*(x+z)-2*a*u)=0 := by
    linear_combination q*h3-a*h1-b*h2-x*hnorm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq)

/-- A Bezout relation with q lifts to every power of q. -/
theorem nonparallel_bezout_power (q c u v : ℤ)
    (h : u*c+v*q=1) (k : ℕ) :
    ∃ a b : ℤ, a*c+b*q^k=1 := by
  induction k with
  | zero => exact ⟨0,1,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,hab⟩ := ih
    refine ⟨a+b*q^k*u,b*v,?_⟩
    rw [pow_succ]
    linear_combination hab+b*q^k*h

/-- Adjacent divisible coordinates force one extra power at the midpoint. -/
theorem nonparallel_recurrence_step (q c a b x y z : ℤ) (k : ℕ)
    (hbez : a*c+b*q^(k+1)=1) (hrec : c*y=q*(x+z))
    (hx : q^k ∣ x) (hz : q^k ∣ z) :
    q^(k+1) ∣ y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hz
  refine ⟨a*(u+v)+b*y,?_⟩
  rw [pow_succ] at hbez ⊢
  linear_combination -y*hbez+a*hrec+a*q*hu+a*q*hv

/-- Every coordinate in the interior of a rotation chain gains a power per layer. -/
theorem nonparallel_chain_interior (q c r s : ℤ) (u : ℕ → ℤ) (N : ℕ)
    (hbez : r * c + s * q = 1)
    (hrec : ∀ (j : ℕ), j + 2 ≤ N →
      c * (u (j + 1)) = q * ((u j) + (u (j + 2))))
    (k i : ℕ) (hlo : k ≤ i) (hhi : i + k ≤ N) :
    (q ^ k) ∣ (u i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b, hab⟩ := nonparallel_bezout_power q c r s hbez (k + 1)
    have hleft : q ^ k ∣ u (i - 1) := ih (i - 1) (by omega) (by omega)
    have hright : q ^ k ∣ u (i + 1) := ih (i + 1) (by omega) (by omega)
    have hstep := hrec (i - 1) (by omega)
    have h1 : (i - 1) + 1 = i := by omega
    have h2 : (i - 1) + 2 = i + 1 := by omega
    rw [h1, h2] at hstep
    exact nonparallel_recurrence_step q c a b (u (i - 1)) (u i)
      (u (i + 1)) k hab hstep hleft hright

/-- One integral rotation step forces its denominator to divide the input norm. -/
theorem nonparallel_integral_step_norm (q a b r s x y u v : ℤ)
    (hbez : r*a+s*q=1) (h1 : q*u=a*x-b*y) (h2 : q*v=b*x+a*y) :
    q ∣ x*x+y*y := by
  refine ⟨r*(u*x+v*y)+s*(x*x+y*y),?_⟩
  linear_combination -(x*x+y*y)*hbez-r*x*h1-r*y*h2

end Fleet661

namespace Fleet661

/-- The actual squared cross label of a point and the negative of another. -/
def antipodalMaskLabel (a b : ℤ × ℤ) : ℤ :=
  (a.1+b.1)^2 + (a.2+b.2)^2

theorem antipodalMaskLabel_comm (a b : ℤ × ℤ) :
    antipodalMaskLabel a b = antipodalMaskLabel b a := by
  unfold antipodalMaskLabel
  ring

/-- A common Gaussian factor gives the exact norm factor, not just a residue envelope. -/
theorem antipodalMask_common_factor (x y u v s t : ℤ) :
    antipodalMaskLabel (x*u-y*v,x*v+y*u) (x*s-y*t,x*t+y*s) =
      (x^2+y^2)*antipodalMaskLabel (u,v) (s,t) := by
  simp only [antipodalMaskLabel]
  ring

/-- Two clean row/column fingerprints allow only the two matchings of their projections. -/
theorem antipodalMask_clean_rectangle (a b c d e f g h : ℕ)
    (hr : (e=a ∧ g=b) ∨ (e=b ∧ g=a))
    (hc : (f=c ∧ h=d) ∨ (f=d ∧ h=c)) :
    ((e,f)=(a,c) ∧ (g,h)=(b,d)) ∨
    ((e,f)=(a,d) ∧ (g,h)=(b,c)) ∨
    ((e,f)=(b,c) ∧ (g,h)=(a,d)) ∨
    ((e,f)=(b,d) ∧ (g,h)=(a,c)) := by
  rcases hr with ⟨r,s⟩ | ⟨r,s⟩ <;>
    rcases hc with ⟨t,u⟩ | ⟨t,u⟩ <;>
    simp [r,s,t,u]

end Fleet661


namespace Fleet661

/-- Every scalar rectangle equality is forced by a separated row and column sum. -/
theorem rectangleGrid_separable {I J : Type*} (a : I → J → ℤ)
    (i0 : I) (j0 : J)
    (h : ∀ i u j v, a i j + a u v = a i v + a u j) (i : I) (j : J) :
    a i j = a i j0 + a i0 j - a i0 j0 := by
  linarith [h i i0 j j0]

/-- The two rectangle matchings give identical attained squared labels. -/
theorem rectangleGrid_equal_labels (x y u v s t a b : ℤ) :
    ((x+s)+(u+a))^2 + ((y+t)+(v+b))^2 =
    ((x+a)+(u+s))^2 + ((y+b)+(v+t))^2 := by
  ring

/-- A four-corner parallelogram inside a disk must pay for both side lengths. -/
theorem rectangleGrid_radius (x y u v s t X : ℤ)
    (h0 : x^2+y^2 ≤ X)
    (h1 : (x+u)^2+(y+v)^2 ≤ X)
    (h2 : (x+s)^2+(y+t)^2 ≤ X)
    (h3 : (x+u+s)^2+(y+v+t)^2 ≤ X) :
    u^2+v^2+s^2+t^2 ≤ 4*X := by
  have h : x^2+y^2+((x+u)^2+(y+v)^2)+((x+s)^2+(y+t)^2)+
      ((x+u+s)^2+(y+v+t)^2) =
      (2*x+u+s)^2+(2*y+v+t)^2+u^2+v^2+s^2+t^2 := by ring
  nlinarith [sq_nonneg (2*x+u+s), sq_nonneg (2*y+v+t)]

/-- Combining exact Gaussian norm-factor witnesses with the radius inequality. -/
theorem rectangleGrid_factor_budget (q1 q2 a b X : ℤ)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : q1*a+q2*b ≤ 4*X) : q1+q2 ≤ 4*X := by
  nlinarith [mul_nonneg hq1 (sub_nonneg.mpr ha), mul_nonneg hq2 (sub_nonneg.mpr hb)]

end Fleet661

namespace Fleet661

/-- Multiplying by a Gaussian integer multiplies the squared radius by its norm. -/
theorem normRectangle_mul_norm (a b x y : ℤ) :
    (a*x-b*y)^2 + (a*y+b*x)^2 = (a^2+b^2)*(x^2+y^2) := by
  ring

/-- Reducing the ratio of two diagonal sums transports them to the same vector. -/
theorem normRectangle_reduced_transport (sx sy tx ty gx gy ux uy vx vy : ℤ)
    (hsx : sx = gx*ux-gy*uy) (hsy : sy = gx*uy+gy*ux)
    (htx : tx = gx*vx-gy*vy) (hty : ty = gx*vy+gy*vx) :
    vx*sx-vy*sy = ux*tx-uy*ty ∧ vx*sy+vy*sx = ux*ty+uy*tx := by
  rw [hsx, hsy, htx, hty]
  constructor <;> ring

/-- Eliminate the rotation denominator from the two exact side and label budgets. -/
theorem normRectangle_radius_product (C M D X L : ℤ)
    (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hC : C ≤ 4*X*D) (hD : M*D ≤ L) (hL : L ≤ 4*X) :
    C*M ≤ 16*X^2 := by
  have hx4 : 0 ≤ 4*X := by omega
  calc
    C*M ≤ (4*X*D)*M := mul_le_mul_of_nonneg_right hC hM
    _ = (4*X)*(M*D) := by ring
    _ ≤ (4*X)*L := mul_le_mul_of_nonneg_left hD hx4
    _ ≤ (4*X)*(4*X) := mul_le_mul_of_nonneg_left hL hx4
    _ = 16*X^2 := by ring

/-- A clean rectangle below the unit-rotation radius threshold requires nonunit denominator. -/
theorem normRectangle_nonunit_needed (C X D : ℤ)
    (hX : 0 ≤ X) (hC : C ≤ 4*X*D) (hbad : 4*X < C) : 1 < D := by
  by_contra! h
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*X by omega)
  linarith

end Fleet661


namespace Fleet661

/-- If a transported parallelogram side vanishes, the two matching residue
equations force both reduced multipliers to vanish at the omitted prime. -/
theorem normRectangle_zero_side_common_factor {K : Type*} [Field K]
    (a b c d e f : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c = 0) (hd : d = 0)
    (h1 : f*a = e*c) (h2 : f*d = e*b) : e = 0 ∧ f = 0 := by
  have hf : f*a = 0 := by simpa [hc] using h1
  have he : e*b = 0 := by simpa [hd] using h2.symm
  exact ⟨(mul_eq_zero.mp he).resolve_right hb, (mul_eq_zero.mp hf).resolve_right ha⟩

end Fleet661


namespace Fleet661

/-- Ordered index pairs containing a specified index, without double counting its loop. -/
def omissionSlotPairs {α : Type*} [DecidableEq α] (s : Finset α) (r : α) :
    Finset (α × α) :=
  (({r} : Finset α) ×ˢ s) ∪ ((s.erase r) ×ˢ ({r} : Finset α))

theorem omissionSlotPairs_card {α : Type*} [DecidableEq α]
    (s : Finset α) (r : α) (hr : r ∈ s) :
    (omissionSlotPairs s r).card = 2*s.card-1 := by
  have hd : Disjoint (({r} : Finset α) ×ˢ s)
      ((s.erase r) ×ˢ ({r} : Finset α)) := by
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    have hfirst : z.1 = r := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
    exact (Finset.mem_erase.mp (Finset.mem_product.mp h2).1).1 hfirst
  rw [omissionSlotPairs, Finset.card_union_of_disjoint hd]
  simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one,
    Finset.card_erase_of_mem hr]
  have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨r, hr⟩
  omega

/-- Distinct prescribed indices can be allocated to the two endpoints in only two ways. -/
theorem omissionTwoSlots_card {α : Type*} [DecidableEq α]
    (r s : α) (h : r ≠ s) :
    ({(r,s),(s,r)} : Finset (α × α)).card = 2 := by
  have hn : (r,s) ≠ (s,r) := fun he => h (congrArg Prod.fst he)
  simp [hn]

/-- An attained label fiber lies in a product of two bounded index-pair sets. -/
theorem omissionTypePalette_bound {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset ((α × α) × (β × β))) (f : ((α × α) × (β × β)) → γ)
    (k : ℕ)
    (hcover : ∀ l ∈ E.image f, ∃ (R : Finset (α × α)) (C : Finset (β × β)),
      E.filter (fun e => f e = l) ⊆ R ×ˢ C ∧
        ((R.card ≤ 2 ∧ C.card ≤ k*k) ∨
         (R.card ≤ k*k ∧ C.card ≤ 2) ∨
         (R.card ≤ 2*k ∧ C.card ≤ 2*k))) :
    E.card ≤ (4*k*k)*(E.image f).card := by
  refine Finset.card_le_mul_card_image E (4*k*k) ?_
  intro l hl
  obtain ⟨R,C,hsub,hcap⟩ := hcover l hl
  have hb := Finset.card_le_card hsub
  rw [Finset.card_product] at hb
  apply hb.trans
  rcases hcap with h | h | h
  · calc
      R.card*C.card ≤ 2*(k*k) := Nat.mul_le_mul h.1 h.2
      _ ≤ 4*(k*k) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
      _ = 4*k*k := by ring
  · calc
      R.card*C.card ≤ (k*k)*2 := Nat.mul_le_mul h.1 h.2
      _ = 2*(k*k) := by ring
      _ ≤ 4*(k*k) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
      _ = 4*k*k := by ring
  · calc
      R.card*C.card ≤ (2*k)*(2*k) := Nat.mul_le_mul h.1 h.2
      _ = 4*k*k := by ring

/-- A small radius excludes a label covered by all but at most one prime. -/
theorem omissionRadius_single_slot_impossible (q p X L : ℕ)
    (hp : 0 < p) (hL : 0 < L) (hcap : L ≤ 4*X)
    (hdiv : q ∣ p*L) (hsmall : 4*X*p < q) : False := by
  have hq : q ≤ p*L := Nat.le_of_dvd (Nat.mul_pos hp hL) hdiv
  have hle : p*L ≤ p*(4*X) := Nat.mul_le_mul_left p hcap
  have he : p*(4*X) = 4*X*p := by ring
  omega

/-- At an exclusive singleton omitted slot, the opposite transport multiplier vanishes. -/
theorem genericCollision_exclusive_slot {K : Type*} [Field K]
    (s t e f : K) (hs : s ≠ 0) (ht : t = 0) (h : f*s = e*t) : f = 0 := by
  have hf : f*s = 0 := by simpa [ht] using h
  exact (mul_eq_zero.mp hf).resolve_right hs

/-- A mismatch of exact omission types forces a nonzero transported side. -/
theorem genericCollision_mismatch {K : Type*} [Field K]
    (a c e f : K) (ha : a ≠ 0) (hc : c = 0) (hf : f ≠ 0) :
    f*a-e*c ≠ 0 := by
  simpa [hc] using mul_ne_zero hf ha

end Fleet661


namespace Fleet661

/-- An affine equation with nonzero coefficient has at most one root. -/
theorem multiblock_affine_root_unique {K : Type*} [Field K]
    (a b x y : K) (ha : a ≠ 0)
    (hx : a*x+b=0) (hy : a*y+b=0) : x=y := by
  apply mul_left_cancel₀ ha
  linear_combination hx-hy

/-- Bounded coefficient totals are decoded exactly by their prime-field residue. -/
theorem multiblock_coefficient_injective {p : ℕ} [Fact p.Prime]
    (a b : ℕ) (u : ZMod p) (ha : a<p) (hb : b<p) (hu : u≠0)
    (h : (a : ZMod p)*u=(b : ZMod p)*u) : a=b := by
  have he : (a : ZMod p)=(b : ZMod p) := mul_right_cancel₀ hu h
  have hv := congrArg ZMod.val he
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

/-- A clean profile injects into the complete attained label palette. -/
theorem multiblock_clean_profile_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P C : Finset α) (f : α → β) (hC : C ⊆ P)
    (hinj : Set.InjOn f (C : Set α)) : C.card ≤ (P.image f).card := by
  calc
    C.card = (C.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.image f).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨x,hC hx,rfl⟩

/-- An isotropic vector with nonzero first coordinate spans its orthogonal line. -/
theorem multiblock_isotropic_line {K : Type*} [Field K]
    (x y u v : K) (hx : x≠0) (hn : x*x+y*y=0)
    (hd : x*u+y*v=0) : x*v-y*u=0 := by
  have h : x*(x*v-y*u)=0 := by
    linear_combination v*hn-y*hd
  exact (mul_eq_zero.mp h).resolve_left hx

/-- Three zero norms force the pairwise inner product to vanish in odd characteristic. -/
theorem multiblock_norm_sum_orthogonal {K : Type*} [Field K]
    (x y u v : K) (h2 : (2 : K)≠0)
    (ha : x*x+y*y=0) (hb : u*u+v*v=0)
    (hs : (x+u)^2+(y+v)^2=0) : x*u+y*v=0 := by
  have h : (2 : K)*(x*u+y*v)=0 := by
    linear_combination hs-ha-hb
  exact (mul_eq_zero.mp h).resolve_left h2

/-- Multiplication of the local profile lower bounds across any finite block set. -/
theorem multiblock_profile_product_lower {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (k v : ι → ℕ)
    (h : ∀ i ∈ S, 3*k i ≤ 2*v i) :
    3^S.card * (∏ i ∈ S, k i) ≤ 2^S.card * (∏ i ∈ S, v i) := by
  revert h
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro h
    have hloc := h a (Finset.mem_insert_self a S)
    have hrest := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      pow_succ, pow_succ]
    calc
      3^S.card*3*(k a * ∏ i ∈ S, k i) =
          (3*k a)*(3^S.card * ∏ i ∈ S, k i) := by ring
      _ ≤ (2*v a)*(2^S.card * ∏ i ∈ S, v i) := Nat.mul_le_mul hloc hrest
      _ = 2^S.card*2*(v a * ∏ i ∈ S, v i) := by ring

end Fleet661


namespace Fleet661

/-- If each bad constraint excludes a single slot, a larger slot set has a survivor. -/
theorem clean_tail_surviving_slot {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (P : Finset β) (bad : β → α)
    (h : P.card < S.card) : ∃ s ∈ S, ∀ p ∈ P, s ≠ bad p := by
  classical
  by_contra hh
  push Not at hh
  have hsub : S ⊆ P.image bad := by
    intro s hs
    obtain ⟨p,hp,he⟩ := hh s hs
    exact Finset.mem_image.mpr ⟨p,hp,he.symm⟩
  have hc : S.card ≤ P.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Two bounded component norms bound their reduced difference norm. -/
theorem clean_tail_reduced_norm_bound (x y u v H P : ℝ)
    (h1 : x^2+y^2 ≤ H^2*P) (h2 : u^2+v^2 ≤ H^2*P) :
    (x-u)^2+(y-v)^2 ≤ 4*H^2*P := by
  nlinarith only [h1,h2,sq_nonneg (x+u),sq_nonneg (y+v)]

/-- A prime larger than a positive reduced norm cannot divide it. -/
theorem clean_tail_large_divisor_impossible (p L C : ℕ)
    (hL : 0<L) (hcap : L≤C) (hp : C<p) (hdiv : p∣L) : False := by
  have hd := Nat.le_of_dvd hL hdiv
  omega

end Fleet661


namespace Fleet661

/-- A shared nonzero residue and equality of norm products force the conjugate
residues to coincide; a nonzero common multiplier then cancels. -/
theorem strong_tail_collision_cancel {K : Type*} [Field K]
    (t g u v s : K) (ht : t≠0) (hg : g≠0)
    (h : t*(g*u+s)=t*(g*v+s)) : u=v := by
  have he := mul_left_cancel₀ ht h
  have hm : g*u=g*v := by linear_combination he
  exact mul_left_cancel₀ hg hm

/-- Counting attained clean profiles by their tails; distinct clean profiles
inject into the full label set. -/
theorem strong_tail_clean_palette_bound {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset α) (T : Finset β) (C : Finset (α × β))
    (f : α × β → γ) (m : ℕ)
    (hsub : C ⊆ E ×ˢ T)
    (hgood : ∀ t ∈ T, m ≤ (C.filter (fun z => z.2=t)).card)
    (hinj : Set.InjOn f (C : Set (α × β))) :
    m*T.card ≤ ((E ×ˢ T).image f).card := by
  have hT : ∀ z ∈ C, z.2 ∈ T := fun z hz =>
    (Finset.mem_product.mp (hsub hz)).2
  calc
    m*T.card = ∑ _t ∈ T, m := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ T, (C.filter (fun z => z.2=t)).card :=
      Finset.sum_le_sum hgood
    _ = C.card := (Finset.card_eq_sum_card_fiberwise
      (f := Prod.snd) (s := C) (t := T) hT).symm
    _ ≤ ((E ×ˢ T).image f).card :=
      multiblock_clean_profile_lower (E ×ˢ T) C f hsub hinj

end Fleet661


namespace Fleet661

open Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology BigOperators

/-- Adapt the already verified 3 mod 4 residue-class divergence argument to 1 mod 4. -/
theorem not_summable_prime_one_mod_four_reciprocals :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 4 = 1 then 1 / (n : ℝ) else 0) := by
  classical
  intro hsum
  let a : ZMod 4 := 1
  let V : ℕ → ℝ := residueClass a
  let w : ℕ → ℝ := fun n => if n.Prime ∧ n % 4 = 1 then 1 / (n : ℝ) else 0
  let e : ℕ → ℝ := fun n => (if n.Prime then 0 else V n) / (n : ℝ)
  let F : ℝ → ℕ → ℝ := fun t n => t * (V n / (n : ℝ) ^ (1 + t))
  have hV (n : ℕ) : 0 ≤ V n := residueClass_nonneg a n
  have hw : Summable w := hsum
  have he : Summable e := summable_residueClass_non_primes_div a
  have hmem (n : ℕ) : (n : ZMod 4) = a ↔ n % 4 = 1 := by
    simpa only [a, Nat.cast_one, Nat.reduceMod] using ZMod.natCast_eq_natCast_iff' n 1 4
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpoint (n : ℕ) : Tendsto (fun t => F t n) (𝓝[>] 0) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      simp [F, V]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hc : ContinuousAt (fun t : ℝ => t * (V n / (n : ℝ) ^ (1 + t))) 0 := by
      fun_prop (disch := positivity)
    simpa only [F, zero_mul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n, ‖F t n‖ ≤ w n + e n := by
    filter_upwards [htpos, htlt] with t ht ht'
    intro n
    have hF : 0 ≤ F t n := mul_nonneg ht.le (div_nonneg (hV n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    by_cases hp : n.Prime
    · by_cases hr : n % 4 = 1
      · have hlog : V n ≤ Real.log (n : ℝ) := (residueClass_le a n).trans vonMangoldt_le_log
        have hn : 0 < (n : ℝ) := by exact_mod_cast hp.pos
        calc
          F t n ≤ t * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + t)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hn.le _)) ht.le
          _ ≤ 1 / (n : ℝ) := ap_scaled_log_le_inv hn
          _ = w n + e n := by simp [w, e, hp, hr]
      · have hnot : (n : ZMod 4) ≠ a := fun hh => hr ((hmem n).mp hh)
        have hz : V n = 0 := by
          apply Set.indicator_of_notMem
          exact hnot
        simp [F, w, e, hp, hr, hz]
    · simp only [w, e, hp, false_and, ↓reduceIte, zero_add]
      by_cases hn : n = 0
      · subst n
        simp [F, V]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hden : (n : ℝ) ≤ (n : ℝ) ^ (1 + t) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + t by linarith))
      calc
        F t n ≤ V n / (n : ℝ) ^ (1 + t) :=
          mul_le_of_le_one_left (div_nonneg (hV n) (Real.rpow_nonneg hn'.le _)) ht'.le
        _ ≤ V n / (n : ℝ) := div_le_div_of_nonneg_left (hV n) hn' hden
  have hlim : Tendsto (fun t => ∑' n, F t n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ))
        (bound := fun n => w n + e n) (hw.add he) hpoint hdom)
  have hunit : IsUnit a := by
    change IsUnit (1 : ZMod 4)
    exact isUnit_one
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound hunit
  have hlin : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto (fun _ : ℝ => C) (𝓝[>] 0) (𝓝 C) := tendsto_const_nhds
    have hmul : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 ((0:ℝ)*C)) := hid.mul hconst
    simpa only [zero_mul] using hmul
  have hfinal : Tendsto (fun t => (∑' n, F t n) + t*C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using hlim.add hlin
  have hbad : (Nat.totient 4 : ℝ)⁻¹ ≤ 0 := by
    apply ge_of_tendsto hfinal
    filter_upwards [htpos, htlt] with t ht ht'
    have hx : 1 + t ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hh := hC hx
    rw [add_sub_cancel_left] at hh
    have hh' := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp hh)
    simp only [F, tsum_mul_left]
    dsimp only [V]
    linarith [hh']
  norm_num [show Nat.totient 4 = 2 by decide] at hbad

theorem exists_prime_one_mod_four_reciprocal_sum_gt (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧ C < ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  let w : ℕ → ℝ := fun p => if p.Prime ∧ p % 4 = 1 then 1 / (p : ℝ) else 0
  have hn : ¬ Summable w := not_summable_prime_one_mod_four_reciprocals
  have hw : 0 ≤ w := by
    intro n
    dsimp only [w]
    split <;> positivity
  have hu : ∃ T : Finset ℕ, C < ∑ n ∈ T, w n := by
    by_contra! hh
    exact hn (summable_of_sum_le hw hh)
  obtain ⟨T, hT⟩ := hu
  refine ⟨T.filter (fun p => p.Prime ∧ p % 4 = 1), fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  simpa only [Finset.sum_filter] using hT


/-- Split-prime reciprocal mass remains unbounded above an arbitrary threshold. -/
theorem exists_split_prime_tail_reciprocal_sum_gt (M : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ M < p) ∧
      C < ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  let w : ℕ → ℝ := fun p => 1 / (p : ℝ)
  obtain ⟨T,hT,hlarge⟩ :=
    exists_prime_one_mod_four_reciprocal_sum_gt (C + ∑ p ∈ Finset.range (M+1), w p)
  let S := T.filter (fun p => M<p)
  let R := T.filter (fun p => ¬ M<p)
  have hsub : R ⊆ Finset.range (M+1) := by
    intro p hp
    have hle := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  have hsmall : (∑ p ∈ R, w p) ≤ ∑ p ∈ Finset.range (M+1), w p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [w]; positivity)
  have hsplit : (∑ p ∈ S, w p) + (∑ p ∈ R, w p) = ∑ p ∈ T, w p := by
    dsimp [S,R]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : M<p <;> simp [h]
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hp
    exact ⟨(hT p ht).1,(hT p ht).2,hm⟩
  · change C < ∑ p ∈ S, w p
    change C + (∑ p ∈ Finset.range (M+1), w p) < ∑ p ∈ T, w p at hlarge
    linarith only [hlarge,hsmall,hsplit]

/-- The weighted mass needed by the multiblock construction can be made
arbitrarily large beyond any prescribed prime threshold. -/
theorem exists_split_prime_tail_weighted_mass_gt (M : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ M < p) ∧
      C < ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨S,hS,hs⟩ :=
    exists_split_prime_tail_reciprocal_sum_gt M (C / Real.log 2)
  refine ⟨S,hS,?_⟩
  calc
    C < (∑ p ∈ S, 1 / (p : ℝ)) * Real.log 2 := (div_lt_iff₀ hlog).mp hs
    _ = ∑ p ∈ S, (1 / (p : ℝ)) * Real.log 2 := Finset.sum_mul ..
    _ ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hS p hp).1.two_le
      have hp0 : 0 ≤ (p:ℝ) := by positivity
      have h := Real.log_le_log (by norm_num : (0:ℝ)<2) hp2
      calc
        (1 / (p:ℝ)) * Real.log 2 = Real.log 2 / (p:ℝ) := by ring
        _ ≤ Real.log (p:ℝ) / (p:ℝ) := div_le_div_of_nonneg_right h hp0

end Fleet661


namespace Fleet661

/-- A single bad-profile test of bounded load on each tail has bounded total mass. -/
theorem localLoad_bad_profile_bound {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (P : Finset α) (T : Finset β) (B : Finset (α × β)) (m : ℕ)
    (hsub : B ⊆ P ×ˢ T)
    (hcap : ∀ t ∈ T, (B.filter (fun z => z.2=t)).card ≤ m) :
    B.card ≤ m*T.card := by
  have ht : ∀ z ∈ B, z.2 ∈ T := fun z hz =>
    (Finset.mem_product.mp (hsub hz)).2
  calc
    B.card = ∑ t ∈ T, (B.filter (fun z => z.2=t)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := B) (t := T) ht
    _ ≤ ∑ _t ∈ T, m := Finset.sum_le_sum hcap
    _ = m*T.card := by simp [Nat.mul_comm]

/-- Assigning each bad profile to one bad test bounds their union by the sum of loads. -/
theorem localLoad_union_budget {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (B : Finset α) (T : Finset β) (f : α → β) (m : β → ℕ)
    (hf : ∀ z ∈ B, f z ∈ T)
    (hcap : ∀ t ∈ T, (B.filter (fun z => f z=t)).card ≤ m t) :
    B.card ≤ ∑ t ∈ T, m t := by
  calc
    B.card = ∑ t ∈ T, (B.filter (fun z => f z=t)).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (s := B) (t := T) hf
    _ ≤ ∑ t ∈ T, m t := Finset.sum_le_sum hcap

/-- A bound on the bad profiles transfers to actual labels through clean injectivity. -/
theorem localLoad_clean_palette_lower {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (good : α → Prop) [DecidablePred good]
    (M : ℕ) (hbad : (P.filter (fun a => ¬ good a)).card ≤ M)
    (hinj : Set.InjOn f ((P.filter good : Finset α) : Set α)) :
    P.card ≤ (P.image f).card + M := by
  have h := Finset.card_filter_add_card_filter_not (s := P) good
  have hgood := multiblock_clean_profile_lower P (P.filter good) f
    (Finset.filter_subset good P) hinj
  omega

/-- At a forced target prime, two exceptional indicators never sum to zero
unless both vanish, since the residue characteristic is odd. -/
theorem forcedDirty_indicator_sum {K : Type*} [Field K]
    (u x y : K) (hu : u ≠ 0) (h2 : (2 : K) ≠ 0)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    u*(x+y)=0 ↔ x=0 ∧ y=0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [hu, h2, one_add_one_eq_two]

end Fleet661


namespace Fleet661

/-- Coordinatewise one-hot sums recover the unordered pair, with multiplicities. -/
theorem clustered_oneHot_pair {α : Type*} [DecidableEq α] (a b c d : α)
    (h : ∀ x : α, (if x = a then 1 else 0 : ℕ) + (if x = b then 1 else 0) =
      (if x = c then 1 else 0) + (if x = d then 1 else 0)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · subst c
    left
    refine ⟨rfl, ?_⟩
    by_contra hbd
    have hh := h b
    simp [hbd] at hh
  · have had : a = d := by
      by_contra hn
      have hh := h a
      simp [hac, hn] at hh
    subst d
    right
    refine ⟨rfl, ?_⟩
    by_contra hbc
    have hh := h b
    simp [hbc] at hh

/-- A bound on actual profile multiplicity gives an attained-label lower bound. -/
theorem clustered_profile_capacity {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (M : ℕ)
    (hcap : ∀ y ∈ P.image f, (P.filter (fun x => f x = y)).card ≤ M) :
    P.card ≤ (P.image f).card * M := by
  have h := localLoad_union_budget P (P.image f) f (fun _ => M)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) hcap
  simpa using h

end Fleet661


namespace Fleet661

/-- Complementary pairs of four imaginary components give opposite imaginary sums. -/
theorem complementReflection_pair_norm (r a b c d x y : ℤ)
    (h : a+b+c+d=0) :
    (x*r-y*(a+b))^2+(x*(a+b)+y*r)^2 =
      (x*r-y*(c+d))^2+(x*(c+d)+y*r)^2 := by
  have hh : c+d = -(a+b) := by omega
  rw [hh]
  ring

/-- On a common affine line in normalized coordinates, an equal norm has
only the identical or reflected imaginary coordinate. -/
theorem complementReflection_norm_fiber (x y z : ℚ)
    (h : x^2+y^2=x^2+z^2) : y=z ∨ y= -z := by
  have hh : (y-z)*(y+z)=0 := by nlinarith
  rcases mul_eq_zero.mp hh with h₁ | h₂
  · left
    linarith
  · right
    linarith

/-- A nonzero imaginary buffer offset obstructs distinct complementary sums. -/
theorem complementReflection_buffer_offset (s t : ℚ)
    (h : (s+t)^2=(s-t)^2) : s=0 ∨ t=0 := by
  have hh : s*t=0 := by nlinarith
  exact mul_eq_zero.mp hh

/-- Four-slot local residue pattern: three ordinary slots and one selected
slot, in odd characteristic. -/
theorem complementReflection_local_signs {K : Type*} [Field K] (r : K)
    (hr : r ≠ 0) (h2 : (2 : K) ≠ 0) :
    r-r=0 ∧ r+r ≠ 0 ∧ r-(-(3*r)) ≠ 0 ∧
      r+(-(3*r))= -(r+r) := by
  have hrr : r+r ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero h2 hr
  have h4 : r-(-(3*r))=(2 : K)*((2 : K)*r) := by ring
  refine ⟨sub_self r, hrr, ?_, ?_⟩
  · rw [h4]
    exact mul_ne_zero h2 (mul_ne_zero h2 hr)
  · ring

/-- The three buffer profile residues 4u,u,0 are disjoint in characteristic
different from two and three. -/
theorem complementReflection_buffer_residues {K : Type*} [Field K] (u : K)
    (hu : u ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (4*u ≠ 0) ∧ (u ≠ 0) ∧ (4*u ≠ u) := by
  have h4 : (4 : K) = 2*2 := by norm_num
  refine ⟨mul_ne_zero ?_ hu, hu, ?_⟩
  · rw [h4]
    exact mul_ne_zero h2 h2
  · intro h
    have hh : (3 : K)*u=0 := by
      calc
        (3 : K)*u = 4*u-u := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact (mul_ne_zero h3 hu) hh

end Fleet661

namespace Fleet661

/-- Once one nonzero residue coordinate agrees, equal products force the other. -/
theorem pinnedRotation_other_residue {K : Type*} [Field K] (a b c d : K)
    (ha : a ≠ 0) (hac : a = c) (h : a*b = c*d) : b=d := by
  subst c
  have hh : a*(b-d)=0 := by
    rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)

/-- A nonzero integral difference in a scalar sublattice has squared norm
at least the square of its scalar modulus. -/
theorem pinnedRotation_scalar_lower (C x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    C^2 ≤ (C*x)^2+(C*y)^2 := by
  have hxy : 1 ≤ x^2+y^2 := by
    rcases h with hx | hy
    · have hx' : 1 ≤ x^2 := by
        rcases lt_or_gt_of_ne hx with hn | hp
        · have : x ≤ -1 := by omega
          nlinarith [sq_nonneg (x+1)]
        · have : 1 ≤ x := by omega
          nlinarith [sq_nonneg (x-1)]
      nlinarith [sq_nonneg y]
    · have hy' : 1 ≤ y^2 := by
        rcases lt_or_gt_of_ne hy with hn | hp
        · have : y ≤ -1 := by omega
          nlinarith [sq_nonneg (y+1)]
        · have : 1 ≤ y := by omega
          nlinarith [sq_nonneg (y-1)]
      nlinarith [sq_nonneg x]
  calc
    C^2 = C^2*1 := by ring
    _ ≤ C^2*(x^2+y^2) := mul_le_mul_of_nonneg_left hxy (sq_nonneg C)
    _ = (C*x)^2+(C*y)^2 := by ring

/-- Equal norms bound the squared difference by four times the norm. -/
theorem pinnedRotation_difference_upper (a b c d D : ℤ)
    (hu : a^2+b^2=D) (hv : c^2+d^2=D) :
    (a-c)^2+(b-d)^2 ≤ 4*D := by
  nlinarith [sq_nonneg (a+c), sq_nonneg (b+d)]

/-- Eliminate the reduced denominator from the shared-pin budget. -/
theorem pinnedRotation_budget (C C0 D L X : ℤ)
    (hC0 : 0 ≤ C0) (hD : C^2 ≤ 4*D)
    (hL : C0*D ≤ L) (hX : L ≤ 4*X) : C0*C^2 ≤ 16*X := by
  have hh := mul_le_mul_of_nonneg_left hD hC0
  nlinarith

/-- The Gaussian products of g with 1+iT and 1-iT have identical norms. -/
theorem pinnedRotation_conjugate_products (a b T : ℤ) :
    (a-b*T)^2+(b+a*T)^2 = (a+b*T)^2+(b-a*T)^2 := by ring

end Fleet661


namespace Fleet661

/-- Multiplication of Gaussian integer coordinates multiplies squared norms. -/
theorem rotationProduct_mul_norm (a b c d : ℤ) :
    (a*c-b*d)^2+(a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring

/-- A nonzero scalar CRT factor has at least the square of its scalar modulus. -/
theorem rotationProduct_factor_lower (C T : ℤ) (h : C ∣ T) (hT : T ≠ 0) :
    C^2 ≤ 1+T^2 := by
  obtain ⟨k,hk⟩ := h
  have hk0 : k ≠ 0 := by
    intro hz
    apply hT
    rw [hk, hz, mul_zero]
  have hb := pinnedRotation_scalar_lower C k 0 (Or.inl hk0)
  have hb' : C^2 ≤ T^2 := by simpa [← hk] using hb
  linarith

/-- The lower bound multiplies over independent CRT-constrained factors. -/
theorem rotationProduct_norm_lower {ι : Type*} (S : Finset ι) (C T : ι → ℤ)
    (h : ∀ i ∈ S, C i ∣ T i ∧ T i ≠ 0) :
    (∏ i ∈ S, C i ^ 2) ≤ ∏ i ∈ S, (1+T i ^ 2) := by
  exact Finset.prod_le_prod (fun i _ => sq_nonneg (C i))
    (fun i hi => rotationProduct_factor_lower (C i) (T i) (h i hi).1 (h i hi).2)

/-- Algebraic elimination of the product norm for a strictly subperiod lift.
U represents the numerator M^(2b) and E the product of variable-slot primes. -/
theorem rotationProduct_buffer_cost (M E s X U P : ℝ)
    (hs : 0 < s) (hE : 0 < E) (hX : X < M^2*s^2)
    (hL : s*P ≤ 4*X) (hP : U ≤ E^2*P) :
    U < 4*E^2*M^2*s := by
  have h1 := mul_le_mul_of_nonneg_left hP (le_of_lt hs)
  have h2 := mul_le_mul_of_nonneg_left hL (sq_nonneg E)
  have h3 := mul_lt_mul_of_pos_left hX (show 0 < 4*E^2 by positivity)
  have hh : s*U < s*(4*E^2*M^2*s) := by nlinarith only [h1,h2,h3]
  by_contra! hn
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn (le_of_lt hs))) hh

/-- An attained circle fiber of one pin has at most two points per distance
from any distinct second pin. The conclusion is the actual image count. -/
theorem rotationProduct_circle_second_pin (A : Finset (ℝ × ℝ))
    (x y x' y' L : ℝ) (hpin : x ≠ x' ∨ y ≠ y')
    (hcircle : ∀ a ∈ A, (a.1-x)^2+(a.2-y)^2=L) :
    A.card ≤ 2*(A.image (fun a => (a.1-x')^2+(a.2-y')^2)).card := by
  by_contra hn
  obtain ⟨a,ha,b,hb,c,hc,hd1,hd2,hdet⟩ :=
    fixed_real_color_small_pin_noncollinear_triple A x' y' (not_le.mp hn)
  let u := b.1-a.1
  let v := b.2-a.2
  let s := c.1-a.1
  let t := c.2-a.2
  change u*t-v*s ≠ 0 at hdet
  have hb0 : u^2+v^2 = 2*((x-a.1)*u+(y-a.2)*v) := by
    dsimp [u,v]
    linear_combination (hcircle b hb) - (hcircle a ha)
  have hc0 : s^2+t^2 = 2*((x-a.1)*s+(y-a.2)*t) := by
    dsimp [s,t]
    linear_combination (hcircle c hc) - (hcircle a ha)
  have hb1 : u^2+v^2 = 2*((x'-a.1)*u+(y'-a.2)*v) := by
    dsimp [u,v]
    linear_combination -hd1
  have hc1 : s^2+t^2 = 2*((x'-a.1)*s+(y'-a.2)*t) := by
    dsimp [s,t]
    linear_combination -hd2
  have hC := circle_three_center_cramer u v s t (x-a.1) (y-a.2) hb0 hc0
  have hC' := circle_three_center_cramer u v s t (x'-a.1) (y'-a.2) hb1 hc1
  have hx : (2*(u*t-v*s))*((x-a.1)-(x'-a.1))=0 := by
    linear_combination hC.1 - hC'.1
  have hy : (2*(u*t-v*s))*((y-a.2)-(y'-a.2))=0 := by
    linear_combination hC.2 - hC'.2
  have hd : 2*(u*t-v*s) ≠ 0 := mul_ne_zero (by norm_num) hdet
  have hx' := (mul_eq_zero.mp hx).resolve_left hd
  have hy' := (mul_eq_zero.mp hy).resolve_left hd
  rcases hpin with h | h
  · exact h (by linarith)
  · exact h (by linarith)

end Fleet661


namespace Fleet661

/-- Equal product norms and a common nonzero coordinate force the other
coordinate to agree.  Used in the split-prime factor rigidity argument. -/
theorem sharedStar_product_rigidity {F : Type*} [Field F]
    (a b c d : F) (ha : a ≠ 0) (hac : a = c) (hn : a*b = c*d) :
    b = d := by
  subst c
  exact mul_left_cancel₀ ha hn

/-- A shared unit component of equal-norm factors forces both split
components to agree, even when the other component is zero. -/
theorem sharedStar_split_rigidity {F : Type*} [Field F]
    (a b c d : F) (hn : a*b = c*d)
    (h : (a = c ∧ a ≠ 0) ∨ (b = d ∧ b ≠ 0)) :
    a = c ∧ b = d := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨h1, sharedStar_product_rigidity a b c d h2 h1 hn⟩
  · exact ⟨sharedStar_product_rigidity b a d c h2 h1
      (by simpa only [mul_comm b a, mul_comm d c] using hn), h1⟩

/-- Equal norms and a nonzero lattice-scale difference force a quadratic
cost; no scalar-conjugate parametrization is assumed. -/
theorem sharedStar_equalNorm_cost (a b c d C k l : ℤ)
    (hn : a^2+b^2 = c^2+d^2) (hx : a-c=C*k) (hy : b-d=C*l)
    (hne : k ≠ 0 ∨ l ≠ 0) : C^2 ≤ 4*(a^2+b^2) := by
  have hlow := pinnedRotation_scalar_lower C k l hne
  have hdiff : (a-c)^2+(b-d)^2 ≤ 4*(a^2+b^2) := by
    nlinarith only [hn, sq_nonneg (a+c), sq_nonneg (b+d)]
  rw [hx, hy] at hdiff
  exact hlow.trans hdiff

end Fleet661


namespace Fleet661

/-- The actual squared norm at the distinguished pin of a coupled chord.
The two real coordinate pairs represent norm-one complex numbers. -/
theorem coupledChord_pin_identity (a b c d : ℝ)
    (hu : a^2+b^2=1) (hv : c^2+d^2=1) :
    (1+a*c-b*d-a)^2+(a*d+b*c-b)^2 =
      3+2*(a*c-b*d)-2*a-2*c := by
  calc
    _ = (a^2+b^2)*(c^2+d^2)+(a^2+b^2)+1+
          2*(a*c-b*d)-2*a-2*(a^2+b^2)*c := by ring
    _ = _ := by rw [hu,hv]; ring

/-- Exchanging the two binary words preserves the distinguished-pin label. -/
theorem coupledChord_pin_symmetry (a b c d : ℝ)
    (hu : a^2+b^2=1) (hv : c^2+d^2=1) :
    (1+a*c-b*d-a)^2+(a*d+b*c-b)^2 =
      (1+c*a-d*b-c)^2+(c*b+d*a-d)^2 := by
  rw [coupledChord_pin_identity a b c d hu hv,
      coupledChord_pin_identity c d a b hv hu]
  ring

/-- Two split-axis vectors attain a unit norm exactly when their
nonzero coordinates lie on opposite axes. -/
theorem coupledChord_axis_sum_unit {F : Type*} [Field F]
    (a b c d : F) (h₁ : a*b=0) (h₂ : c*d=0) :
    (a+c)*(b+d) ≠ 0 ↔ (a ≠ 0 ∧ d ≠ 0) ∨ (c ≠ 0 ∧ b ≠ 0) := by
  rcases mul_eq_zero.mp h₁ with ha | hb <;>
    rcases mul_eq_zero.mp h₂ with hc | hd <;>
    simp_all

/-- A first-component witness and a second-component witness suffice to
find a mixed unit norm in an antipodal palette in odd characteristic. -/
theorem coupledChord_primitive_witness {F : Type*} [Field F]
    (a b c d : F) (h2 : (2:F) ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0) :
    (a+a)*(b+b) ≠ 0 ∨ (c+c)*(d+d) ≠ 0 ∨ (a+c)*(b+d) ≠ 0 := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · exact Or.inr (Or.inr (by simpa [hb,hc] using mul_ne_zero ha hd))
    · right
      left
      rw [← two_mul c, ← two_mul d]
      exact mul_ne_zero (mul_ne_zero h2 hc) (mul_ne_zero h2 hd)
  · left
    rw [← two_mul a, ← two_mul b]
    exact mul_ne_zero (mul_ne_zero h2 ha) (mul_ne_zero h2 hb)

end Fleet661

namespace Fleet661

/-- The nonzero split component of a fixed pin decodes the opposite
component of a cross-copy endpoint. -/
theorem multilevel_buffer_decode {F : Type*} [Field F]
    (a u v b c : F) (ha : a ≠ 0) (hu : u ≠ 0)
    (h : (u*b)*(a*v) = (u*c)*(a*v)) (hv : v ≠ 0) : b = c := by
  have hh : (u*(a*v))*(b-c) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero hu (mul_ne_zero ha hv)))

/-- Three corners of an axis-aligned unit square force its circle
center to be the half-integral midpoint. -/
theorem multilevel_three_corner_center (x y : ℝ)
    (h₁ : x^2+y^2 = (x-1)^2+y^2)
    (h₂ : x^2+y^2 = x^2+(y-1)^2) : 2*x=1 ∧ 2*y=1 := by
  constructor <;> nlinarith only [h₁,h₂]

/-- A distinct prime-power gap is recovered by truncating the valuation. -/
theorem multilevel_gap_decode (c d v : ℕ) (hd : d ≤ c)
    (h : if d = 0 then c ≤ v else v = c-d) : c - min c v = d := by
  by_cases hz : d = 0
  · subst d
    simp only at h
    rw [min_eq_left h, Nat.sub_self]
  · rw [if_neg hz] at h
    rw [h, min_eq_right (Nat.sub_le _ _)]
    omega

end Fleet661

namespace Fleet661

/-- Equal real components of equal Euclidean norms leave only the two
conjugate choices for the imaginary component. -/
theorem weightedGap_equal_real_or_conjugate (x y u v : ℝ)
    (hN : x^2+y^2=u^2+v^2) (hx : x=u) : y=v ∨ y = -v := by
  subst u
  have h : (y-v)*(y+v)=0 := by nlinarith only [hN]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith only [h]
  · right; linarith only [h]

/-- Equal radius and equal pinned distance imply identical dot products. -/
theorem weightedGap_equal_radius_dot (a b x y u v : ℝ)
    (hN : x^2+y^2=u^2+v^2)
    (hL : (a+x)^2+(b+y)^2=(a+u)^2+(b+v)^2) :
    a*x+b*y=a*u+b*v := by
  nlinarith only [hN,hL]

/-- Dot and cross coordinates preserve the norm up to the pin norm. -/
theorem weightedGap_dot_cross_norm (a b x y : ℝ) :
    (a*x+b*y)^2+(a*y-b*x)^2=(a^2+b^2)*(x^2+y^2) := by
  ring

/-- Equal radius and pinned distance force equality or sign reversal in
the cross coordinate. This is independent of any generic angle choice. -/
theorem weightedGap_equal_radius_cross_sign (a b x y u v : ℝ)
    (hN : x^2+y^2=u^2+v^2)
    (hL : (a+x)^2+(b+y)^2=(a+u)^2+(b+v)^2) :
    a*y-b*x=a*v-b*u ∨ a*y-b*x= -(a*v-b*u) := by
  apply weightedGap_equal_real_or_conjugate (a*x+b*y) (a*y-b*x) (a*u+b*v) (a*v-b*u)
  · rw [weightedGap_dot_cross_norm, weightedGap_dot_cross_norm, hN]
  · exact weightedGap_equal_radius_dot a b x y u v hN hL

/-- Finite layer-cake formula for nonnegative integer quotas. -/
theorem weightedGap_layercake {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (q : ι → ℕ) (N : ℕ) (hq : ∀ i ∈ I, q i ≤ N) :
    (∑ i ∈ I, q i) = ∑ t ∈ Finset.range N, (I.filter (fun i => t < q i)).card := by
  calc
    _ = ∑ i ∈ I, ∑ t ∈ Finset.range N, if t < q i then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hwi := hq i hi
      rw [← Finset.sum_filter]
      have hf : (Finset.range N).filter (fun t => t < q i) = Finset.range (q i) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf]
      simp
    _ = ∑ t ∈ Finset.range N, ∑ i ∈ I, if t < q i then (1:ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter]
      simp

/-- Threshold-cardinality dominance implies dominance of total quota mass. -/
theorem weightedGap_threshold_mass {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (D : Finset κ) (q : ι → ℕ) (m : κ → ℕ) (N : ℕ)
    (hq : ∀ i ∈ I, q i ≤ N) (hm : ∀ d ∈ D, m d ≤ N)
    (hlevels : ∀ t < N, (I.filter (fun i => t < q i)).card ≤
      (D.filter (fun d => t < m d)).card) :
    (∑ i ∈ I, q i) ≤ ∑ d ∈ D, m d := by
  rw [weightedGap_layercake I q N hq, weightedGap_layercake D m N hm]
  exact Finset.sum_le_sum (fun t ht => hlevels t (Finset.mem_range.mp ht))

/-- Removing bad gap categories loses at most their number times the
maximum quota, not the total mass of the original index box. -/
theorem weightedGap_good_mass {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (m : ι → ℕ) (bad : ι → Prop) [DecidablePred bad]
    (n n0 : ℕ) (hMass : n ≤ ∑ d ∈ D, m d) (hCap : ∀ d ∈ D, m d ≤ n0) :
    n ≤ (∑ d ∈ D.filter (fun d => ¬ bad d), m d) + (D.filter bad).card*n0 := by
  have hsplit : (∑ d ∈ D.filter (fun d => ¬ bad d), m d) +
      (∑ d ∈ D.filter bad, m d) = ∑ d ∈ D, m d := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : bad d <;> simp [h]
  have hb : (∑ d ∈ D.filter bad, m d) ≤ (D.filter bad).card*n0 := by
    calc
      _ ≤ ∑ _d ∈ D.filter bad, n0 :=
        Finset.sum_le_sum (fun d hd => hCap d (Finset.mem_filter.mp hd).1)
      _ = _ := by simp
  omega

end Fleet661

namespace Fleet661

/-- Actual distance identity in the shared-bisector scalar coordinates. -/
theorem sharedLines_norm_identity (T x y : ℤ) :
    ((1+T^2)*x-(T^2-1)*y)^2+(2*T*y)^2 =
      (1+T^2)*((1+T^2)*(x-y)^2+4*x*y) := by
  ring

/-- Reflected endpoints give the same actual squared label along the bisector. -/
theorem sharedLines_reflected_pair (a b x y : ℝ) :
    (a-x)^2+(b-(b+y))^2 = (a-x)^2+(b-(b-y))^2 := by
  ring

/-- A small product difference cannot cancel a nonzero integral gap term. -/
theorem sharedLines_product_decode (q a b c d : ℤ) (hq : 0 < q)
    (hl : -q < 4*(a*b-c*d)) (hu : 4*(a*b-c*d) < q)
    (h : q*(a-b)^2+4*a*b=q*(c-d)^2+4*c*d) : a*b=c*d := by
  have he : q*((a-b)^2-(c-d)^2) = -4*(a*b-c*d) := by
    linear_combination h
  by_contra hn
  have hne : (a-b)^2-(c-d)^2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    apply hn
    linarith only [he]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hh : (a-b)^2-(c-d)^2 ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hq)
    linarith only [he,hm,hu]
  · have hh : 1 ≤ (a-b)^2-(c-d)^2 := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hq)
    linarith only [he,hm,hl]

/-- Equal products and squared gaps determine an unordered pair up to joint sign. -/
theorem sharedLines_pair_decode (a b c d : ℤ) (hp : a*b=c*d)
    (hg : (a-b)^2=(c-d)^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨
      (a= -d ∧ b= -c) ∨ (a= -c ∧ b= -d) := by
  have hs : (a+b)^2=(c+d)^2 := by nlinarith only [hp,hg]
  have h1 : (a+b-(c+d))*(a+b+(c+d))=0 := by nlinarith only [hs]
  have h2 : (a-b-(c-d))*(a-b+(c-d))=0 := by nlinarith only [hg]
  rcases mul_eq_zero.mp h1 with h1 | h1 <;> rcases mul_eq_zero.mp h2 with h2 | h2
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩

/-- Integer dot-product gap excludes another line group in the separated range. -/
theorem sharedLines_group_exclusion (q Q L R I : ℤ)
    (hq : 0 < q) (hR : R ≤ Q-1) (hLI : L*I < q) :
    q*R+L*I < q*Q := by
  have h := mul_le_mul_of_nonneg_left hR (le_of_lt hq)
  linarith only [h,hLI]

end Fleet661

namespace Fleet661

/-- Removing separation does not create more than two scalar pairs at a fixed gap and label. -/
theorem nongenericLocal_fixed_gap (T a b c d : ℤ)
    (hg : a-b=c-d)
    (he : (a+b)^2+T^2*(a-b)^2=(c+d)^2+T^2*(c-d)^2) :
    (a=c ∧ b=d) ∨ (a= -d ∧ b= -c) := by
  rw [hg] at he
  have hs : (a+b)^2=(c+d)^2 := by linarith only [he]
  have h : (a+b-(c+d))*(a+b+(c+d))=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp h with h | h
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

/-- Coupling the buffer and scalar sums transports the common actual norm. -/
theorem nongenericLocal_coupled_norm (t T u d C x y : ℤ)
    (hs : x+y=t*u) (hg : x-y=d) (hc : u^2+T^2*d^2=C) :
    (x+y)^2+(T*t)^2*(x-y)^2=t^2*C := by
  rw [hs,hg,← hc]
  ring

/-- A common local label forces a product divisibility at the full gap modulus. -/
theorem nongenericLocal_gap_divisibility (T S a b c d k l : ℤ)
    (h1 : a-b=S*k) (h2 : c-d=S*l)
    (he : (a+b)^2+T^2*(a-b)^2=(c+d)^2+T^2*(c-d)^2) :
    (T*S)^2 ∣ (a+b-(c+d))*(a+b+(c+d)) := by
  refine ⟨l^2-k^2, ?_⟩
  calc
    (a+b-(c+d))*(a+b+(c+d)) = T^2*((c-d)^2-(a-b)^2) := by
      linear_combination he
    _ = (T*S)^2*(l^2-k^2) := by rw [h1,h2]; ring

/-- Coprime side cancellation transports the full prime-power cost. -/
theorem nongenericLocal_coprime_cancel (D a b : ℤ) (hc : IsCoprime D b)
    (hd : D ∣ a*b) : D ∣ a := by
  obtain ⟨r,s,hr⟩ := hc
  obtain ⟨k,hk⟩ := hd
  refine ⟨r*a+s*k, ?_⟩
  calc
    a = a*(r*D+s*b) := by rw [hr,mul_one]
    _ = D*(r*a+s*k) := by linear_combination s*hk

/-- Three coefficients of an extra-pin polynomial identify the signed scalar data. -/
theorem nongenericLocal_extra_coeff_decode (a b e c d f : ℤ) (ha : a ≠ 0)
    (h4 : a^2=c^2) (h3 : a*(e-b)=c*(f-d)) (h1 : a*(e+b)=c*(f+d)) :
    (a=c ∧ b=d ∧ e=f) ∨ (a= -c ∧ b= -d ∧ e= -f) := by
  have h : (a-c)*(a+c)=0 := by nlinarith only [h4]
  rcases mul_eq_zero.mp h with h | h
  · have hc : c=a := by omega
    subst c
    have hb2 : 2*(a*(b-d))=0 := by linear_combination h1-h3
    have hb : a*(b-d)=0 := by omega
    have he2 : 2*(a*(e-f))=0 := by linear_combination h1+h3
    have he : a*(e-f)=0 := by omega
    left
    exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left ha),
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha)⟩
  · have hc : c= -a := by omega
    subst c
    have hb2 : 2*(a*(b+d))=0 := by linear_combination h1-h3
    have hb : a*(b+d)=0 := by omega
    have he2 : 2*(a*(e+f))=0 := by linear_combination h1+h3
    have he : a*(e+f)=0 := by omega
    right
    have hb' := (mul_eq_zero.mp hb).resolve_left ha
    have he' := (mul_eq_zero.mp he).resolve_left ha
    exact ⟨by omega, by omega, by omega⟩

end Fleet661

namespace Fleet661

/-- The target-line direction has norm q, for q=1+T^2. -/
theorem movingMask_target_direction_norm (T : ℤ) :
    ((1+T^2)-2)^2+(2*T)^2=(1+T^2)^2 := by
  ring

/-- The two highest vector terms encode the relative angle and scalar slope difference. -/
theorem movingMask_angle_dot (a b c d u v : ℤ) :
    (d-b)*(a*u-c*v)+(a-c)*(b*u-d*v)=(b*c-a*d)*(v-u) := by
  ring

/-- A nonconstant quadratic with nonzero leading term has at most two roots at a level. -/
theorem movingMask_line_two (A B C y z w : ℤ) (ha : A ≠ 0)
    (hyz : y ≠ z) (hyw : y ≠ w)
    (h1 : A*y^2+B*y+C=A*z^2+B*z+C)
    (h2 : A*y^2+B*y+C=A*w^2+B*w+C) : z=w := by
  have h3 : (y-z)*(A*(y+z)+B)=0 := by linear_combination h1
  have h4 : (y-w)*(A*(y+w)+B)=0 := by linear_combination h2
  have h5 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hyz)
  have h6 := (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hyw)
  have h7 : A*(z-w)=0 := by linear_combination h5-h6
  exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left ha)

/-- Perturbation of a squared norm, given a bound on its dot term and residual norm. -/
theorem movingMask_perturbation (a b x y E F : ℝ)
    (hd : |a*x+b*y| ≤ E) (hn : x^2+y^2 ≤ F) :
    |(a+x)^2+(b+y)^2-(a^2+b^2)| ≤ 2*E+F := by
  have h := abs_le.mp hd
  apply abs_le.mpr
  constructor
  · nlinarith only [h.1, hn, sq_nonneg x, sq_nonneg y]
  · nlinarith only [h.2, hn]

/-- An explicit uniform small-residual condition for separation of angular bins. -/
theorem movingMask_error_small (Q v : ℝ)
    (hQ : 1 ≤ Q) (hv : 0 ≤ v) (h : 10*Q*v < 1) :
    8*Q*v+4*Q*v^2 < 1 := by
  have hp : 0 ≤ (Q-1)*v := mul_nonneg (sub_nonneg.mpr hQ) hv
  have hs : v < 1/10 := by nlinarith only [h,hp]
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hp0 : 0 ≤ Q*v := mul_nonneg hQ0 hv
  have hm : 0 ≤ (Q*v)*(1-4*v) := mul_nonneg hp0 (by linarith only [hs])
  nlinarith only [h,hm,hp0]

/-- Disjoint normalized angular bins contain no common attained label. -/
theorem movingMask_bin_separation (L L' R S E : ℝ)
    (h1 : |L-2*R| ≤ E) (h2 : |L'-2*S| ≤ E)
    (h : R+E < S) : L ≠ L' := by
  have h3 := (abs_le.mp h1).2
  have h4 := (abs_le.mp h2).1
  intro he
  linarith only [h3,h4,h,he]

end Fleet661

namespace Fleet661

/-- A pair equidistant at the base point with perpendicular difference is equidistant
at every point on the affine pin line. -/
theorem crossAngle_line_witness (ax ay ux uy bx bY cx cy t : ℤ)
    (hd : ux*(bx-cx)+uy*(bY-cy)=0)
    (h : (ax-bx)^2+(ay-bY)^2=(ax-cx)^2+(ay-cy)^2) :
    (ax+t*ux-bx)^2+(ay+t*uy-bY)^2=
      (ax+t*ux-cx)^2+(ay+t*uy-cy)^2 := by
  linear_combination h-2*t*hd

/-- Conversely two distinct pins force the perpendicular-difference condition. -/
theorem crossAngle_two_pins_force_axis (ax ay ux uy bx bY cx cy t s : ℤ)
    (hne : s ≠ t)
    (ht : (ax+t*ux-bx)^2+(ay+t*uy-bY)^2=
      (ax+t*ux-cx)^2+(ay+t*uy-cy)^2)
    (hs : (ax+s*ux-bx)^2+(ay+s*uy-bY)^2=
      (ax+s*ux-cx)^2+(ay+s*uy-cy)^2) :
    ux*(bx-cx)+uy*(bY-cy)=0 := by
  have h : (2*(s-t))*(ux*(bx-cx)+uy*(bY-cy))=0 := by
    linear_combination ht-hs
  have h2 : 2*(s-t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  exact (mul_eq_zero.mp h).resolve_left h2

/-- The scaled Cramer solution for two line directions: first coordinate. -/
theorem crossAngle_cramer_first (a b c d e f : ℤ) :
    (a*d-b*c)*e=(e*d-f*c)*a+(a*f-b*e)*c := by ring

/-- The scaled Cramer solution for two line directions: second coordinate. -/
theorem crossAngle_cramer_second (a b c d e f : ℤ) :
    (a*d-b*c)*f=(e*d-f*c)*b+(a*f-b*e)*d := by ring

/-- Complementary intersection, first coordinate; the sign-plus version follows
by replacing T with -T. -/
theorem crossAngle_complement_first (a b T v : ℤ) (h : a*v=b*(T^2-1)) :
    a*(T^2-1)*(2*T+v)-b*((1+T^2)^2-2*T*(2*T+v))=
    a*(T^2-1)*(2*T-v)+b*((1+T^2)^2-2*T*(2*T-v)) := by
  linear_combination 2*(T^2-1)*h

/-- Complementary intersection, second coordinate. -/
theorem crossAngle_complement_second (a b T v : ℤ) (h : a*v=b*(T^2-1)) :
    b*(T^2-1)*(2*T+v)+a*((1+T^2)^2-2*T*(2*T+v))=
    -b*(T^2-1)*(2*T-v)+a*((1+T^2)^2-2*T*(2*T-v)) := by
  linear_combination (-4*T)*h

end Fleet661

namespace Fleet661

/-- Multiplication by the conjugate of an equal-norm axis. -/
theorem crossAxis_scaled_distance (a b q x u v : ℤ) :
    (a^2+b^2)*((q*(a*x-b*q)-u)^2+(q*(b*x+a*q)-v)^2)=
      ((a^2+b^2)*q*x-(a*u+b*v))^2+
      ((a^2+b^2)*q^2-(a*v-b*u))^2 := by
  ring

/-- Equality of two reflected-pair distance progressions is an exact divisor equation. -/
theorem crossAxis_difference_factor (W x y a b v w : ℤ) :
    (W*x-a)^2+v^2=(W*y-b)^2+w^2 ↔
    (W*(x-y)-a+b)*(W*(x+y)-a-b)=w^2-v^2 := by
  constructor <;> intro h <;> linear_combination h

end Fleet661

namespace Fleet661

/-- An equal-norm Gaussian axis transports the entire local progression. -/
theorem nonconjugate_axis_norm (a b Q x v : ℤ) (h : a^2+b^2=Q) :
    (a*x-b*v)^2+(b*x+a*v)^2=Q*(x^2+v^2) := by
  calc
    (a*x-b*v)^2+(b*x+a*v)^2=(a^2+b^2)*(x^2+v^2) := by ring
    _ = Q*(x^2+v^2) := by rw [h]

/-- Agreeing split orientations give a zero product of component differences. -/
theorem nonconjugate_split_agree {K : Type*} [Field K] (a b c d : K)
    (ha : a=0) (hc : c=0) : (a-c)*(b-d)=0 := by
  rw [ha,hc,sub_self,zero_mul]

/-- Opposite split orientations give a nonzero product of component differences. -/
theorem nonconjugate_split_disagree {K : Type*} [Field K] (a b c d : K)
    (ha : a=0) (hb : b≠0) (hc : c≠0) (hd : d=0) : (a-c)*(b-d)≠0 := by
  rw [ha,hd,zero_sub,sub_zero]
  exact mul_ne_zero (neg_ne_zero.mpr hc) hb

/-- Two rational-modulus-divisible reflected endpoints force the perpendicular residue. -/
theorem nonconjugate_reflection_residue {K : Type*} [Field K] (t x y z c : K)
    (ht : t≠0) (h2 : (2:K)≠0) (hy : x=t*y) (hz : x=t*z)
    (hs : y+z=2*c) : y=c := by
  have h : t*(y-z)=0 := by rw [mul_sub,← hy,← hz,sub_self]
  have he : y=z := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht)
  have h' : 2*(y-c)=0 := by linear_combination hs+he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h2)

/-- The actual perpendicular-square difference has the full squared modulus factor. -/
theorem nonconjugate_reflection_square_factor (Q v w D E : ℤ)
    (hv : Q ∣ v) (hw : Q ∣ w) (h : D*E=w^2-v^2) : Q^2 ∣ D*E := by
  obtain ⟨v',hv'⟩ := hv
  obtain ⟨w',hw'⟩ := hw
  refine ⟨w'^2-v'^2, ?_⟩
  rw [h,hv',hw']
  ring

end Fleet661

namespace Fleet661

/-- Exact division of the squared cross distance by the common axis norm. -/
theorem unitQuotient_scaled_norm (a b Q x u v : ℤ) (h : a^2+b^2=Q) :
    (a*x-b-Q*u)^2+(b*x+a-Q*v)^2 =
      Q*((x-(a*u+b*v))^2+(1-(a*v-b*u))^2) := by
  subst Q
  ring

/-- The two split components of the normalized difference give its residue. -/
theorem unitQuotient_split_residue {K : Type*} [Field K]
    (t x c d u v : K) (hx : x = -t) (hd : d = 0) :
    (x+t-c*u)*(x-t-d*v)=2*t*c*u := by
  rw [hx,hd]
  ring

/-- A unit split component cancels in the matching-orientation residue equality. -/
theorem unitQuotient_matching_cancel {K : Type*} [Field K]
    (t z u v : K) (ht : t ≠ 0) (hz : z ≠ 0) (h2 : (2:K) ≠ 0)
    (h : 2*t*u*z=2*t*v*z) : u=v := by
  have hp : (2*t*z)*(u-v)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left
    (mul_ne_zero (mul_ne_zero h2 ht) hz))

/-- A nonzero integer imaginary coordinate divisible by a common product forces cost. -/
theorem unitQuotient_imaginary_cost (M a b : ℤ)
    (hb : b ≠ 0) (hm : M ∣ 2*b) : M^2 ≤ 4*(a^2+b^2) := by
  obtain ⟨k,hk⟩ := hm
  have hk0 : k ≠ 0 := by
    intro he
    rw [he,mul_zero] at hk
    exact hb (by omega)
  have hk1 : 1 ≤ k^2 := by
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have hp : 0 ≤ (k+1)*(k-1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith only [hp]
    · have hp : 0 ≤ (k+1)*(k-1) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp]
  have hh : 0 ≤ M^2*(k^2-1) := mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hk1)
  have he : 4*b^2=M^2*k^2 := by
    calc
      4*b^2=(2*b)^2 := by ring
      _=(M*k)^2 := by rw [hk]
      _=M^2*k^2 := by ring
  nlinarith only [hh,he,sq_nonneg a]

/-- Among five binary words a single coordinate separates at most six pairs. -/
theorem unitQuotient_five_bit (a b c d e : Bool) :
    (let delta := fun x y : Bool => if x ≠ y then (1:ℕ) else 0
     delta a b + delta a c + delta a d + delta a e +
     delta b c + delta b d + delta b e + delta c d + delta c e +
     delta d e) ≤ 6 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Weighted Plotkin comparison with a separate rational-divisor weight. -/
theorem unitQuotient_five_weight (W V C S : ℝ)
    (hlo : 10*(2*W-C) ≤ S) (hhi : S ≤ 6*(3*W+V)) :
    W ≤ 3*V+5*C := by
  linarith only [hlo,hhi]

/-- A nonzero split coefficient detects the one-sided zero status of a quotient. -/
theorem unitQuotient_zero_detect {K : Type*} [Field K] (t c z : K)
    (ht : t ≠ 0) (hc : c ≠ 0) (h2 : (2:K) ≠ 0) :
    2*t*c*z=0 ↔ z=0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero h2 ht) hc)
  · intro h
    rw [h,mul_zero]

end Fleet661

namespace Fleet661

/-- Chord coupling gives equality of actual normalized residual vectors. -/
theorem chordCoupling_residual (a b c d x y t : ℤ)
    (h : x-y=t*((a-c)^2+(b-d)^2)) :
    x-(a*(t*(a-c))+b*(t*(b-d))) =
      y-(c*(t*(a-c))+d*(t*(b-d))) ∧
    1-(a*(t*(b-d))-b*(t*(a-c))) =
      1-(c*(t*(b-d))-d*(t*(a-c))) := by
  constructor
  · linear_combination h
  · ring

/-- The coupled scalar schedule realizes the required chord displacement. -/
theorem chordCoupling_schedule (M Q c k0 L x y j k : ℤ)
    (hQ : Q=5*M) (h : x-y=4*M*c*(k0+5*(L-1))) :
    x+4*c*Q*j-(y+4*c*Q*k)=4*M*c*(k0+5*(L-1+j-k)) := by
  subst Q
  linear_combination h

/-- Equal norm and equal perpendicular projection fix the squared parallel projection. -/
theorem chordCoupling_projection_square (a b c d u v : ℤ)
    (hn : a^2+b^2=c^2+d^2) (hp : a*v-b*u=c*v-d*u) :
    (a*u+b*v)^2=(c*u+d*v)^2 := by
  calc
    (a*u+b*v)^2=(a^2+b^2)*(u^2+v^2)-(a*v-b*u)^2 := by ring
    _=(c^2+d^2)*(u^2+v^2)-(c*v-d*u)^2 := by rw [hn,hp]
    _=(c*u+d*v)^2 := by ring

/-- At a nonzero pin the parallel and perpendicular projections recover the axis. -/
theorem chordCoupling_projection_injective (a b c d u v : ℤ)
    (hz : u^2+v^2≠0) (hr : a*u+b*v=c*u+d*v)
    (hi : a*v-b*u=c*v-d*u) : a=c ∧ b=d := by
  have ha : (a-c)*(u^2+v^2)=0 := by linear_combination u*hr+v*hi
  have hb : (b-d)*(u^2+v^2)=0 := by linear_combination v*hr-u*hi
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hz),
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hz)⟩

/-- Three equal-norm axes sharing a perpendicular projection include a repeated axis. -/
theorem chordCoupling_projection_three (a b c d e f u v : ℤ)
    (hz : u^2+v^2≠0)
    (hn1 : a^2+b^2=c^2+d^2) (hn2 : a^2+b^2=e^2+f^2)
    (hp1 : a*v-b*u=c*v-d*u) (hp2 : a*v-b*u=e*v-f*u) :
    (a=c ∧ b=d) ∨ (a=e ∧ b=f) ∨ (c=e ∧ d=f) := by
  have hs1 := chordCoupling_projection_square a b c d u v hn1 hp1
  have hs2 := chordCoupling_projection_square a b e f u v hn2 hp2
  have h1 : (a*u+b*v-(c*u+d*v))*(a*u+b*v+(c*u+d*v))=0 := by
    linear_combination hs1
  have h2 : (a*u+b*v-(e*u+f*v))*(a*u+b*v+(e*u+f*v))=0 := by
    linear_combination hs2
  rcases mul_eq_zero.mp h1 with h1 | h1
  · exact Or.inl (chordCoupling_projection_injective a b c d u v hz (sub_eq_zero.mp h1) hp1)
  · rcases mul_eq_zero.mp h2 with h2 | h2
    · exact Or.inr (Or.inl (chordCoupling_projection_injective a b e f u v hz (sub_eq_zero.mp h2) hp2))
    · have hd : c*u+d*v=e*u+f*v := by linear_combination h1-h2
      exact Or.inr (Or.inr (chordCoupling_projection_injective c d e f u v hz hd (hp1.symm.trans hp2)))

/-- Three consecutive scalar values bound the gcd of a normalized spectrum. -/
theorem chordCoupling_second_difference (x w v : ℤ) :
    ((x+2*w)^2+v^2)-2*((x+w)^2+v^2)+(x^2+v^2)=2*w^2 := by
  ring

end Fleet661

namespace Fleet661

/-- The active one-sided product alone is bounded by the full varying product. -/
theorem activeOneSided_product_bound (P M E H C : ℝ)
    (hM : 1≤M) (hE : E≤H*C) (h : (P*M)^2≤4*E) :
    P^2≤4*H*C := by
  have hm : 0≤M^2-1 := by nlinarith only [sq_nonneg (M-1),hM]
  have hp := mul_nonneg (sq_nonneg P) hm
  nlinarith only [hp,h,hE]

/-- Complementary active products cannot both lie below the singleton threshold. -/
theorem activeOneSided_complement (P A B C H : ℝ)
    (hP : P=A*B) (h : P>4*C*H) :
    A^2>4*C*H ∨ B^2>4*C*H := by
  by_cases hA : A^2>4*C*H
  · exact Or.inl hA
  · right
    by_contra! hB
    have hA' : A^2≤4*C*H := le_of_not_gt hA
    nlinarith only [sq_nonneg (A-B),hA',hB,hP,h]

/-- Rearranged weighted Plotkin bound with the active one-sided log weight. -/
theorem activeOneSided_weighted_fiber (W V A C t : ℝ)
    (hd : 0<W+4*A-V-2*C)
    (h : 2*(t-1)*(2*W+2*A-C)≤t*(3*W+V)) :
    t≤1+(3*W+V)/(W+4*A-V-2*C) := by
  have hb : (t-1)*(W+4*A-V-2*C)≤3*W+V := by
    nlinarith only [h]
  have hc := (le_div_iff₀ hd).mpr hb
  linarith only [hc]

/-- Five axes sharing a residue impose a stronger one-sided log cost. -/
theorem activeOneSided_five_weight (W V A C T : ℝ)
    (hlo : 10*(2*W+2*A-C)≤T) (hhi : T≤6*(3*W+V)) :
    W+10*A≤3*V+5*C := by
  linarith only [hlo,hhi]

/-- Flipped roots sharing the actual residual force the vector to be 2i. -/
theorem chordInverse_equal_residual_components {K : Type*} [Field K]
    (a b t : K) (ht : t≠0) (h2 : (2:K)≠0)
    (hm : a-b*t= -2*t) (hp : a+b*t=2*t) :
    a=0 ∧ b=2 := by
  have ha : 2*a=0 := by linear_combination hm+hp
  have hb : (2*t)*(b-2)=0 := by linear_combination hp-hm
  exact ⟨(mul_eq_zero.mp ha).resolve_left h2,
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (mul_ne_zero h2 ht))⟩

/-- The exact scalar displacement enforces the inverse congruence. -/
theorem chordInverse_congruence {K : Type*} [Field K] (a b l M : K)
    (ha : a≠0) (hN : a^2+b^2=0) (h : b^2*l*M=a) :
    1+a*l*M=0 := by
  have hh : a*(1+a*l*M)=0 := by linear_combination (l*M)*hN-h
  exact (mul_eq_zero.mp hh).resolve_left ha

/-- The inverse congruence conversely supplies the required split displacement. -/
theorem chordInverse_reverse {K : Type*} [Field K] (a b l M : K)
    (hN : a^2+b^2=0) (h : 1+a*l*M=0) :
    b^2*l*M=a := by
  linear_combination (l*M)*hN-a*h

end Fleet661

namespace Fleet661

/-- Exact normalized norm equality is a factored scalar equation. -/
theorem nonassoc_complement_factor {K : Type*} [CommRing K]
    (a b x y al be : K) :
    (x-a*al-b*be)^2+(1-a*be+b*al)^2 =
      (y-a*al+b*be)^2+(1-a*be-b*al)^2 ↔
    (x-y-2*b*be)*(x+y-2*a*al) = -4*b*al*(1-a*be) := by
  constructor <;> intro h <;> linear_combination h

/-- At a differing split prime actual norm equality forces the common projection to vanish. -/
theorem nonassoc_split_projection {K : Type*} [Field K]
    (a b x y al be : K) (hb : b ≠ 0) (h8 : (8:K) ≠ 0)
    (hN : a^2+b^2=0) (hx : b*x=a) (hy : b*y= -a)
    (hf : (x-y-2*b*be)*(x+y-2*a*al) = -4*b*al*(1-a*be)) :
    al=0 := by
  have hs0 : b*(x+y)=0 := by linear_combination hx+hy
  have hs : x+y=0 := (mul_eq_zero.mp hs0).resolve_left hb
  have hd : b*(x-y)=2*a := by linear_combination hx-hy
  have hc : b*((x-y-2*b*be)*(x+y-2*a*al)) =
      (2*a-2*b^2*be)*(-2*a*al) := by
    calc
      b*((x-y-2*b*be)*(x+y-2*a*al)) =
          (b*(x-y)-2*b^2*be)*(x+y-2*a*al) := by ring
      _ = _ := by rw [hd,hs,zero_sub]; ring
  have hz : (8*b^2)*al=0 := by
    linear_combination b*hf-hc+4*al*hN
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h8 (pow_ne_zero 2 hb))

/-- Full-complement rational support gives the signed divisor equation. -/
theorem nonassoc_divisor_decode (a b M E j k al be ell d e : ℤ)
    (hM : M ≠ 0) (hE : E ≠ 0) (hd : d=2*M*j) (he : e=2*E*k)
    (ha : al=M*E*ell) (hf : d*e= -4*b*al*(1-a*be)) :
    j*k= -b*ell*(1-a*be) := by
  rw [hd,he,ha] at hf
  have hh : (4*M*E)*(j*k+b*ell*(1-a*be))=0 := by
    linear_combination hf
  have h0 := (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℤ) ≠ 0) hM) hE)
  linear_combination h0

/-- Two zero dot products force their determinant times each pin coordinate to vanish. -/
theorem nonassoc_dot_det {K : Type*} [CommRing K] (u v u' v' x y : K)
    (h : u*x+v*y=0) (h' : u'*x+v'*y=0) :
    (u*v'-v*u')*x=0 ∧ (u*v'-v*u')*y=0 := by
  constructor
  · linear_combination v'*h-v*h'
  · linear_combination u*h'-u'*h

/-- A nonzero integral projection multiple has an explicit radial cost. -/
theorem nonassoc_projection_cost (u v x y M T ell : ℝ)
    (hn : u^2+v^2=M) (ha : u*x+v*y=T*ell)
    (hl : 1≤ell^2) : T^2≤M*(x^2+y^2) := by
  have h : (u*x+v*y)^2+(u*y-v*x)^2=(u^2+v^2)*(x^2+y^2) := by ring
  rw [ha,hn] at h
  have hle := mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hl)
  nlinarith only [h,hle,sq_nonneg (u*y-v*x)]

end Fleet661

namespace Fleet661

/-- A nonzero dot product makes the determinant-norm inequality strict. -/
theorem tripleDet_norm_strict (a b c d : ℝ) (hd : a*c+b*d≠0) :
    (a*d-b*c)^2<(a^2+b^2)*(c^2+d^2) := by
  have h : (a*d-b*c)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) := by ring
  have hp : 0<(a*c+b*d)^2 := sq_pos_of_ne_zero hd
  nlinarith only [h,hp]

/-- A nonzero divisor multiple inherits the strict determinant budget. -/
theorem tripleDet_divisor_cost (m k d B C : ℝ)
    (he : d=m*k) (hk : 1≤k^2) (hs : d^2<B*C) : m^2<B*C := by
  rw [he] at hs
  have h := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hk)
  nlinarith only [h,hs]

/-- Multiply three strict matching determinant budgets and cancel their common weight. -/
theorem tripleDet_weight_product (A B C D BU CU DU Z : ℝ)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hD : 0<D)
    (hBU : 0<BU) (hCU : 0<CU) (hDU : 0<DU) (hZ : 0<Z)
    (hp : B*C*D=BU*CU*DU*Z)
    (h1 : (A*BU)^2<C*D) (h2 : (A*CU)^2<B*D)
    (h3 : (A*DU)^2<B*C) : A^3<Z := by
  have hCU2 : 0<(A*CU)^2 := sq_pos_of_ne_zero (ne_of_gt (mul_pos hA hCU))
  have hDU2 : 0<(A*DU)^2 := sq_pos_of_ne_zero (ne_of_gt (mul_pos hA hDU))
  have hCD : 0<C*D := mul_pos hC hD
  have hBD : 0<B*D := mul_pos hB hD
  have h12 : (A*BU)^2*(A*CU)^2<(C*D)*(B*D) := by
    calc
      (A*BU)^2*(A*CU)^2<(C*D)*(A*CU)^2 := mul_lt_mul_of_pos_right h1 hCU2
      _ < (C*D)*(B*D) := mul_lt_mul_of_pos_left h2 hCD
  have h123 : (A*BU)^2*(A*CU)^2*(A*DU)^2<(C*D)*(B*D)*(B*C) := by
    calc
      (A*BU)^2*(A*CU)^2*(A*DU)^2<(C*D)*(B*D)*(A*DU)^2 :=
        mul_lt_mul_of_pos_right h12 hDU2
      _ < (C*D)*(B*D)*(B*C) := mul_lt_mul_of_pos_left h3 (mul_pos hCD hBD)
  have hh : (A^3*(BU*CU*DU))^2<((BU*CU*DU)*Z)^2 := by
    calc
      (A^3*(BU*CU*DU))^2=(A*BU)^2*(A*CU)^2*(A*DU)^2 := by ring
      _ < (C*D)*(B*D)*(B*C) := h123
      _ = (B*C*D)^2 := by ring
      _ = _ := by rw [hp]
  have hpos : 0<BU*CU*DU := mul_pos (mul_pos hBU hCU) hDU
  have hl : A^3*(BU*CU*DU)<(BU*CU*DU)*Z := by
    by_contra! hle
    have hp1 : 0≤(BU*CU*DU)*Z := (mul_pos hpos hZ).le
    have hp2 : 0≤A^3*(BU*CU*DU) := le_trans hp1 hle
    have hs := mul_le_mul hle hle hp1 hp2
    exact (not_lt_of_ge (by simpa only [pow_two] using hs)) hh
  by_contra! hle
  have hm := mul_le_mul_of_nonneg_right hle hpos.le
  rw [mul_comm Z (BU*CU*DU)] at hm
  exact (not_lt_of_ge hm) hl

end Fleet661

namespace Fleet661

/-- A rational support prime rules out a doubled scalar distance on the same axis. -/
theorem rationalSupport_scalar_injective (p x y a b r : ℤ)
    (hp : ¬ p ∣ 2*r) (hx : p ∣ x-r) (hy : p ∣ y-r) (ha : p ∣ a)
    (he : (x-a)^2+b^2=(y-a)^2+b^2) : x=y := by
  by_contra hne
  have hf : (x-y)*(x+y-2*a)=0 := by linear_combination he
  have hs : x+y=2*a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne))
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨w, hw⟩ := ha
  apply hp
  refine ⟨2*w-u-v, ?_⟩
  linear_combination hs-hu-hv+2*hw

/-- The two genuinely different block-coupled residual vectors have equal norms. -/
theorem fourAxis_equal_norm (b c l : ℤ) :
    (l+b*(c*l-1))^2+(1-c*l+b*l)^2 =
      (l-b*(c*l-1))^2+(1-c*l-b*l)^2 := by
  ring

/-- In the matching block the two constructed scalars have the same required residue. -/
theorem fourAxis_matching_residue {R : Type*} [CommRing R]
    (b c E t : R) (hb : b=0) (hE : E=1) (ht : 2*t=c) :
    2*(E*t)+2*b*c*(E*t)-b=c ∧ 2*(E*t)-2*b*c*(E*t)+b=c := by
  constructor
  · simpa [hb,hE] using ht
  · simpa [hb,hE] using ht

/-- In the differing block the two constructed scalars have opposite required residues. -/
theorem fourAxis_differing_residue {R : Type*} [CommRing R]
    (b c E t : R) (hE : E=0) :
    2*(E*t)+2*b*c*(E*t)-b= -b ∧ 2*(E*t)-2*b*c*(E*t)+b=b := by
  simp [hE]

/-- The explicit reflected edge has the same raw squared norm. -/
theorem fourAxis_reflection_distance (a b u v : ℤ) :
    ((-a)-(-u))^2+(b-v)^2=(a-u)^2+(b-v)^2 := by
  ring

end Fleet661

namespace Fleet661

/-- Over a residue ring, an isotropic pin with a unit coordinate forces an orthogonal secant to be isotropic. -/
theorem supportSecant_norm_zero {R : Type*} [CommRing R]
    (a d u v e : R) (hd : e*d=1) (hn : a^2+d^2=0)
    (ho : a*u+d*v=0) : u^2+v^2=0 := by
  have h : d^2*(u^2+v^2) =
      (a^2+d^2)*u^2+(d*v-a*u)*(a*u+d*v) := by ring
  rw [hn,ho] at h
  have h0 : d^2*(u^2+v^2)=0 := by simpa using h
  calc
    u^2+v^2 = (e*d)^2*(u^2+v^2) := by rw [hd]; ring
    _ = e^2*(d^2*(u^2+v^2)) := by ring
    _ = 0 := by rw [h0]; ring

/-- Exact equal-distance equation after cancellation of the rational scale and primitive secant gcd. -/
theorem supportSecant_bisector (Q g a d x y x' y' u v : ℤ)
    (hQ : Q≠0) (hg : g≠0)
    (hx : x-x'=g*u) (hy : y-y'=g*v)
    (he : (a-Q*x)^2+(d-Q*y)^2=(a-Q*x')^2+(d-Q*y')^2) :
    2*(a*u+d*v)=Q*((x+x')*u+(y+y')*v) := by
  have hf : Q*g*(2*(a*u+d*v)-Q*((x+x')*u+(y+y')*v))=0 := by
    linear_combination -he-Q*(2*a-Q*(x+x'))*hx-Q*(2*d-Q*(y+y'))*hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (mul_ne_zero hQ hg))

/-- A common rational support gives an additional secant radius cost. -/
theorem supportSecant_radius_cost (Q R U X : ℝ)
    (h1 : Q*R≤U) (h2 : R^2*U≤4*X^2) :
    Q*R^3≤4*X^2 := by
  calc
    Q*R^3 = R^2*(Q*R) := by ring
    _ ≤ R^2*U := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    _ ≤ 4*X^2 := h2

/-- Local rectangular groups along a primitive Gaussian direction have the exact same norm polynomial. -/
theorem supportGrid_norm_identity {R : Type*} [CommRing R]
    (Q s c j k u v a b : R) :
    (Q*(a+s*c*u)-k*v-Q*(a+s*j*u))^2+
      (Q*(b+s*c*v)+k*u-Q*(b+s*j*v))^2 =
      (u^2+v^2)*((Q*s*(c-j))^2+k^2) := by
  ring

/-- For three heights the common divisor of the normalized labels divides the second difference. -/
theorem supportGrid_second_difference (R x k w : ℤ) :
    R*(x^2+(k+2*w)^2)-2*R*(x^2+(k+w)^2)+R*(x^2+k^2)=
      2*R*w^2 := by
  ring

/-- The same primitive direction is compatible with only one isotropic orientation. -/
theorem supportSecant_unique_root {F : Type*} [Field F]
    (a d b e u v : F) (hv : v≠0)
    (h₁ : d*u=a*v) (h₂ : e*u=b*v) : a*e=b*d := by
  have h : v*(a*e-b*d)=0 := by
    linear_combination d*h₂-e*h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hv)

end Fleet661

namespace Fleet661

/-- Complex multiplication multiplies squared Euclidean norms. -/
theorem ladder_norm_mul {R : Type*} [CommRing R] (a b c d : R) :
    (a*c-b*d)^2+(a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by
  ring

/-- Two split components multiply to the squared norm. -/
theorem ladder_split_norm {F : Type*} [Field F] (x y t : F)
    (ht : t^2 = -1) : (x+y*t)*(x-y*t)=x^2+y^2 := by
  linear_combination -y^2*ht

/-- A split evaluation respects Gaussian multiplication. -/
theorem ladder_split_mul {F : Type*} [Field F] (a b c d t : F)
    (ht : t^2 = -1) :
    (a*c-b*d)+(a*d+b*c)*t=(a+b*t)*(c+d*t) := by
  linear_combination -b*d*ht

/-- Opposite split zeros and unit residual components force the mixed norm to be a unit. -/
theorem ladder_mixed_components_nonzero {F : Type*} [Field F]
    (a b c d x y z w : F) (ha : a=0) (hd : d=0)
    (hb : b≠0) (hc : c≠0) (hy : y≠0) (hz : z≠0) :
    (a*x-c*z)*(b*y-d*w)≠0 := by
  rw [ha, hd, zero_mul, zero_mul, zero_sub, sub_zero]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc hz)) (mul_ne_zero hb hy)

/-- A smaller prime-power layer with unit residual cannot meet a higher layer. -/
theorem ladder_power_layer_disjoint (q a b : ℤ) (i j : ℕ)
    (hq : q≠0) (ha : ¬ q ∣ a) (hij : i<j) :
    q^i*a ≠ q^j*b := by
  intro he
  have hj : j=i+(j-i-1)+1 := by omega
  rw [hj,pow_succ,pow_add] at he
  have hh : q^i*(a-q*(q^(j-i-1)*b))=0 := by
    linear_combination he
  apply ha
  exact ⟨q^(j-i-1)*b, sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hq))⟩

/-- Common complex multiplication transports actual squared distance labels. -/
theorem ladder_distance_transport {R : Type*} [CommRing R]
    (a b c d x y : R) :
    ((x*a-y*b)-(x*c-y*d))^2+((x*b+y*a)-(x*d+y*c))^2 =
      (x^2+y^2)*((a-c)^2+(b-d)^2) := by
  ring

end Fleet661

namespace Fleet661

/-- First Cramer numerator for two equal-radius lattice secants. -/
theorem triangle_cramer_x {R : Type*} [CommRing R]
    (a b q x y u v : R)
    (h1 : 2*(a*x+b*y)=q*(x^2+y^2))
    (h2 : 2*(a*u+b*v)=q*(u^2+v^2)) :
    2*(x*v-y*u)*a=q*((x^2+y^2)*v-(u^2+v^2)*y) := by
  linear_combination v*h1-y*h2

/-- Second Cramer numerator for two equal-radius lattice secants. -/
theorem triangle_cramer_y {R : Type*} [CommRing R]
    (a b q x y u v : R)
    (h1 : 2*(a*x+b*y)=q*(x^2+y^2))
    (h2 : 2*(a*u+b*v)=q*(u^2+v^2)) :
    2*(x*v-y*u)*b=q*((u^2+v^2)*x-(x^2+y^2)*u) := by
  linear_combination x*h2-u*h1

/-- Odd modulus and a primitive numerator imply determinant divisibility. -/
theorem triangle_det_dvd (a b q x y u v s t k l m : ℤ)
    (h1 : 2*(a*x+b*y)=q*(x^2+y^2))
    (h2 : 2*(a*u+b*v)=q*(u^2+v^2))
    (hc : a*s+b*t+q*k=1) (ho : 2*l+q*m=1) :
    q ∣ x*v-y*u := by
  have hx := triangle_cramer_x a b q x y u v h1 h2
  have hy := triangle_cramer_y a b q x y u v h1 h2
  have hd : 2*(x*v-y*u)=q*(s*((x^2+y^2)*v-(u^2+v^2)*y)+
      t*((u^2+v^2)*x-(x^2+y^2)*u)+2*k*(x*v-y*u)) := by
    linear_combination s*hx+t*hy-2*(x*v-y*u)*hc
  refine ⟨l*(s*((x^2+y^2)*v-(u^2+v^2)*y)+
    t*((u^2+v^2)*x-(x^2+y^2)*u)+2*k*(x*v-y*u))+m*(x*v-y*u), ?_⟩
  linear_combination l*hd-(x*v-y*u)*ho

/-- Complex multiplication scales a planar determinant by squared norm. -/
theorem triangle_gaussian_det_scale {R : Type*} [CommRing R]
    (a b x y u v : R) :
    (a*x-b*y)*(a*v+b*u)-(a*y+b*x)*(a*u-b*v)=
      (a^2+b^2)*(x*v-y*u) := by
  ring

/-- Actual fourfold equal-radius pattern after clearing the rational center. -/
theorem partial_moduli_fourfold {R : Type*} [CommRing R] (q : R) :
    (q^2-2)^2+(3*q)^2=(q^2-2)^2+(3*q-6*q)^2 ∧
    (q^2-2)^2+(3*q)^2=(q^2-2-2*q^2)^2+(3*q-2*q)^2 ∧
    (q^2-2)^2+(3*q)^2=(q^2-2-2*q^2)^2+(3*q-4*q)^2 := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end Fleet661

namespace Fleet661.IncidenceMasks

-- Exact common-label identity for consecutive Boolean layers.
theorem incidence_norm (q a b x y u v : ℤ)
    (hx : q * u = x + 1) (hy : q * v = y) :
    (1 + q * (a - (a + u))) ^ 2 + (q * (b - (b + v))) ^ 2 =
      x ^ 2 + y ^ 2 := by
  calc
    _ = (1 - q * u) ^ 2 + (-(q * v)) ^ 2 := by ring
    _ = _ := by rw [hx, hy]; ring

-- The selected split component of the exceptional factor is -1,
-- that of the remaining factors is zero; the complementary sum is -1-c.
theorem private_component_product (c : ℤ) :
    (-c) * (-(-1 - c)) = -c * (1 + c) := by ring

theorem private_component_decode (c : ℤ)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    -c * (1 + c) = if c = 1 then -2 else 0 := by
  rcases hc with h | h | h <;> subst c <;> norm_num

-- Coordinate expansion used to count all actual labels in the independent replay.
theorem squared_norm_expanded (x y u v : ℤ) :
    (x-u)^2 + (y-v)^2 = x^2 + y^2 + u^2 + v^2 - 2*(x*u+y*v) := by ring

end Fleet661.IncidenceMasks

namespace Fleet661

/-- Mixed dot product of two opposite Gaussian rotations. -/
theorem orbit_cross_dot {R : Type*} [CommRing R]
    (a b x y u v : R) :
    (a*x-b*y)*(a*u+b*v)+(a*y+b*x)*(a*v-b*u) =
      (a^2-b^2)*(x*u+y*v)+2*a*b*(x*v-y*u) := by
  ring

/-- The real trace of a Gaussian square. -/
theorem orbit_square_trace {R : Type*} [CommRing R] (a b : R) :
    (a^2-b^2)^2+(2*a*b)^2=(a^2+b^2)^2 := by
  ring

/-- Reduction of the largest differing autocorrelation digit. -/
theorem orbit_top_dvd (p q t a b u v : ℤ)
    (hq : q=p*u) (ht : t=1+p*v) (h : t*a+q*b=0) : p ∣ a := by
  refine ⟨-(v*a+u*b), ?_⟩
  linear_combination h-a*ht-b*hq

/-- An integer digit in the open interval between opposite moduli is unique. -/
theorem orbit_top_unique (p q t a b u v : ℤ)
    (hp : 0<p) (hq : q=p*u) (ht : t=1+p*v) (h : t*a+q*b=0)
    (hl : -p<a) (hu : a<p) : a=0 := by
  obtain ⟨j,hj⟩ := orbit_top_dvd p q t a b u v hq ht h
  rcases lt_trichotomy j 0 with hn | hz | hs
  · have hh : j ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hp)
    rw [mul_neg_one] at hm
    omega
  · simpa [hz] using hj
  · have hh : 1 ≤ j := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hp)
    rw [mul_one] at hm
    omega

end Fleet661

namespace Fleet661

/-- Two elements with fixed sum and product are the roots of the same quadratic. -/
theorem centered_reflection_factor {R : Type*} [CommRing R]
    (a b c d : R) (hs : a+b=c+d) (hp : a*b=c*d) :
    (a-c)*(a-d)=0 := by
  linear_combination a*hs-hp

/-- The domain argument gives one global reflection alternative. -/
theorem centered_reflection_alternative {R : Type*} [CommRing R] [IsDomain R]
    (a b c d : R) (hs : a+b=c+d) (hp : a*b=c*d) : a=c ∨ a=d := by
  rcases mul_eq_zero.mp (centered_reflection_factor a b c d hs hp) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- One nonzero component and the mixed product force the other. -/
theorem centered_mixed_component {R : Type*} [CommRing R] [IsDomain R]
    (a b c : R) (ha : a≠0) (h : a*b=a*c) : b=c := by
  have hh : a*(b-c)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)

/-- Unequal homogeneous degrees are separated except at resonance. -/
theorem centered_nonresonance (a b : ℕ) (ha : 0<a) (hb : a<b)
    (h : b≠2*a) : a<2*a ∧ a<b ∧ 2*a≠b ∧
      2*a<a+b ∧ b<a+b ∧ a+b<2*b := by
  omega

/-- A common displacement translation linearizes the difference of squared norms. -/
theorem exceptional_center_shift {R : Type*} [CommRing R]
    (a b c d x y : R) :
    ((a+x)^2+(b+y)^2)-((c+x)^2+(d+y)^2)=
      a^2+b^2-c^2-d^2+2*(x*(a-c)+y*(b-d)) := by
  ring

/-- Exact lattice equation for a Gaussian-multiple translation. -/
theorem exceptional_gaussian_shift_iff {R : Type*} [CommRing R]
    (a b c d u v x y : R) :
    (a+u*x-v*y)^2+(b+v*x+u*y)^2=(c+u*x-v*y)^2+(d+v*x+u*y)^2 ↔
      2*(u*(a-c)+v*(b-d))*x+2*(-v*(a-c)+u*(b-d))*y=c^2+d^2-a^2-b^2 := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- A common divisor of the two linear coefficients divides the target. -/
theorem exceptional_shift_divisor (a b c g x y : ℤ)
    (ha : g ∣ a) (hb : g ∣ b) (h : a*x+b*y=c) : g ∣ c := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨s*x+t*y, ?_⟩
  linear_combination -h+x*hs+y*ht

/-- Norm comparison of a complex profile and its conjugate with fixed affine origin. -/
theorem exceptional_complement_reflection {R : Type*} [CommRing R]
    (a b u v x y : R) :
    ((a+u*x-v*y)^2+(b+v*x+u*y)^2)-
      ((a+u*x+v*y)^2+(b+v*x-u*y)^2)=4*y*(u*b-v*a) := by
  ring

/-- The inside/outside split-component equations force the excluded residue. -/
theorem exceptional_complement_residue {R : Type*} [CommRing R]
    (d e l : R) (h1 : l=2*d+1-e) (h2 : l=d+1) : e=d := by
  linear_combination h1-h2

end Fleet661

namespace Fleet661

/-- Two simultaneous center shifts give a four-variable linear equation. -/
theorem two_center_affine_norm_iff {R : Type*} [CommRing R]
    (a b c d u v s t x y z w : R) :
    (a+u*x-v*y+s*z-t*w)^2+(b+v*x+u*y+t*z+s*w)^2 =
      (c+u*x-v*y+s*z-t*w)^2+(d+v*x+u*y+t*z+s*w)^2 ↔
    2*(u*(a-c)+v*(b-d))*x+2*(-v*(a-c)+u*(b-d))*y+
      2*(s*(a-c)+t*(b-d))*z+2*(-t*(a-c)+s*(b-d))*w =
      c^2+d^2-a^2-b^2 := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Cramer's two numerator identities for the rank-two center constraint. -/
theorem two_center_cramer {R : Type*} [CommRing R]
    (a b c d u v x y : R) (h₁ : a*x+b*y=u) (h₂ : c*x+d*y=v) :
    (a*d-b*c)*x=d*u-b*v ∧ (a*d-b*c)*y=a*v-c*u := by
  constructor
  · linear_combination d*h₁-b*h₂
  · linear_combination a*h₂-c*h₁

/-- A rank-two system rigidly determines the relative center. -/
theorem two_center_rank_two_unique {R : Type*} [CommRing R] [IsDomain R]
    (a b c d u v x y x' y' : R) (hd : a*d-b*c≠0)
    (h₁ : a*x+b*y=u) (h₂ : c*x+d*y=v)
    (h₃ : a*x'+b*y'=u) (h₄ : c*x'+d*y'=v) :
    x=x' ∧ y=y' := by
  have hx : (a*d-b*c)*(x-x')=0 := by
    linear_combination d*h₁-d*h₃-b*h₂+b*h₄
  have hy : (a*d-b*c)*(y-y')=0 := by
    linear_combination a*h₂-a*h₄-c*h₁+c*h₃
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd)⟩

/-- Cramer's divisibility obstruction over the integers. -/
theorem two_center_rank_two_dvd (a b c d u v x y : ℤ)
    (h₁ : a*x+b*y=u) (h₂ : c*x+d*y=v) :
    (a*d-b*c) ∣ d*u-b*v ∧ (a*d-b*c) ∣ a*v-c*u := by
  obtain ⟨hx, hy⟩ := two_center_cramer a b c d u v x y h₁ h₂
  exact ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩⟩

/-- A common divisor of all four row coefficients must divide the target. -/
theorem two_center_four_coefficient_dvd (a b c d g x y z w t : ℤ)
    (ha : g ∣ a) (hb : g ∣ b) (hc : g ∣ c) (hd : g ∣ d)
    (h : a*x+b*y+c*z+d*w=t) : g ∣ t := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨d', hd'⟩ := hd
  refine ⟨a'*x+b'*y+c'*z+d'*w, ?_⟩
  linear_combination -h+x*ha'+y*hb'+z*hc'+w*hd'

end Fleet661

namespace Fleet661

/-- A fixed element is fixed by every natural power of the multiplier. -/
theorem angular_moment_pow_mul_fixed {R : Type*} [CommMonoid R]
    (a u : R) (h : a*u=u) (n : ℕ) : a^n*u=u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, ih]

/-- First-order binomial expansion with a square-zero perturbation fixed by the real part. -/
theorem angular_moment_square_zero_pow {R : Type*} [CommRing R]
    (a u : R) (ha : a*u=u) (hu : u*u=0) (n : ℕ) :
    (a+u)^n=a^n+(n:R)*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := angular_moment_pow_mul_fixed a u ha n
    have hc : u*a=u := by simpa [mul_comm] using ha
    calc
      (a+u)^(n+1)=(a^n+(n:R)*u)*(a+u) := by rw [pow_succ, ih]
      _=a^n*a+a^n*u+(n:R)*(u*a)+(n:R)*(u*u) := by ring
      _=a^(n+1)+(↑(n+1):R)*u := by
        rw [hn, hc, hu, pow_succ, Nat.cast_succ]
        ring

/-- Exact angular first-order expansion of a common-total conjugate orbit. -/
theorem angular_moment_conjugate_pow {R : Type*} [CommRing R]
    (a u : R) (ha : a*u=u) (hu : u*u=0) (j k : ℕ) :
    -((a+u)^j*(a-u)^k) = -a^(j+k)-((j:R)-(k:R))*u := by
  have hn : a*(-u)=-u := by rw [mul_neg, ha]
  have hn2 : (-u)*(-u)=0 := by simpa using hu
  have hj := angular_moment_pow_mul_fixed a u ha j
  have hk := angular_moment_pow_mul_fixed a u ha k
  rw [sub_eq_add_neg, angular_moment_square_zero_pow a u ha hu j,
    angular_moment_square_zero_pow a (-u) hn hn2 k, pow_add]
  calc
    -((a^j+(j:R)*u)*(a^k+(k:R)*(-u))) =
        -(a^j*a^k)+(k:R)*(a^j*u)-(j:R)*(a^k*u)+(j:R)*(k:R)*(u*u) := by ring
    _ = -(a^j*a^k)-((j:R)-(k:R))*u := by
      rw [hj, hk, hu]
      ring

/-- The split norm changes linearly under a square-zero perturbation. -/
theorem angular_moment_split_norm_delta {R : Type*} [CommRing R]
    (a b x y t : R) (ht : t*t=0) :
    (a+t*x)*(b+t*y)-a*b=t*(a*y+b*x) := by
  linear_combination x*y*ht

/-- A common shift annihilating both component differences preserves their norm difference. -/
theorem angular_moment_split_shift_invariant {R : Type*} [CommRing R]
    (a b c d x y : R) (hx : x*(b-d)=0) (hy : y*(a-c)=0) :
    (a+x)*(b+y)-(c+x)*(d+y)=a*b-c*d := by
  linear_combination hx+hy

/-- Decode the right moment first, then the left, at an opposing inside prime. -/
theorem angular_moment_two_stage_decode {R : Type*} [CommRing R] [IsDomain R]
    (i j beta cA cB : R) (hb : beta≠0) (ha : cA≠0) (hc : cB≠0)
    (hB : cB*j=0) (hA : cA*(j-beta*i)=0) : i=0 ∧ j=0 := by
  have hj := (mul_eq_zero.mp hB).resolve_left hc
  have hd := (mul_eq_zero.mp hA).resolve_left ha
  have hi : beta*i=0 := by linear_combination -hd+hj
  exact ⟨(mul_eq_zero.mp hi).resolve_left hb, hj⟩

end Fleet661


namespace Fleet661

/-- Equal real parts and norms determine a Gaussian pair up to conjugation. -/
theorem radial_rooks_real_norm_decode (x y u v : ℤ)
    (hre : x = u) (hn : x*x+y*y = u*u+v*v) : y = v ∨ y = -v := by
  subst u
  have h : (y-v)*(y+v)=0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

/-- Exact norm expansion for the antipodal mixed vector. -/
theorem radial_rooks_plus_norm (a b c d : ℤ) :
    (a+c)^2+(b+d)^2 = (a^2+b^2)+(c^2+d^2)+2*(a*c+b*d) := by ring

/-- Squared norm of the relative product. -/
theorem radial_rooks_relative_norm (a b c d : ℤ) :
    (a*c+b*d)^2+(b*c-a*d)^2 = (a^2+b^2)*(c^2+d^2) := by ring

/-- Fixed radial levels and equal antipodal distance decode the relative product. -/
theorem radial_rooks_fixed_radial_decode (a b c d e f g h : ℤ)
    (hA : a^2+b^2=e^2+f^2) (hB : c^2+d^2=g^2+h^2)
    (hD : (a+c)^2+(b+d)^2=(e+g)^2+(f+h)^2) :
    a*c+b*d=e*g+f*h ∧
      (b*c-a*d=f*g-e*h ∨ b*c-a*d= -(f*g-e*h)) := by
  have hR : a*c+b*d=e*g+f*h := by nlinarith
  have hN : (a*c+b*d)*(a*c+b*d)+(b*c-a*d)*(b*c-a*d) =
      (e*g+f*h)*(e*g+f*h)+(f*g-e*h)*(f*g-e*h) := by
    calc
      _ = (a^2+b^2)*(c^2+d^2) := by
        simpa only [pow_two] using radial_rooks_relative_norm a b c d
      _ = (e^2+f^2)*(g^2+h^2) := by rw [hA, hB]
      _ = _ := by simpa only [pow_two] using (radial_rooks_relative_norm e f g h).symm
  exact ⟨hR, radial_rooks_real_norm_decode _ _ _ _ hR hN⟩

end Fleet661

namespace Fleet661

-- Research only. Abstract final decoding step, not a proof of Erdos661.
theorem rooksAnchor_injective {T S P : Type*}
    (label factor : T → S → ℕ) (proj : T → S → P)
    (residual : P → S → ℕ)
    (hf : ∀ t s, label t s = factor t s * residual (proj t s) s)
    (hpos : ∀ p s, 0 < residual p s)
    (hdecode : ∀ t u s v, label t s = label u v →
      s = v ∧ proj t s = proj u v)
    (hfactor : ∀ t u s, proj t s = proj u s →
      factor t s = factor u s → t = u) :
    Function.Injective (fun z : T × S => label z.1 z.2) := by
  rintro ⟨t, s⟩ ⟨u, v⟩ heq
  change label t s = label u v at heq
  obtain ⟨hsv, hp⟩ := hdecode t u s v heq
  subst v
  have hm : factor t s * residual (proj u s) s =
      factor u s * residual (proj u s) s := by
    rw [hf t s, hf u s, hp] at heq
    exact heq
  have hfac : factor t s = factor u s :=
    mul_right_cancel₀ (Nat.ne_of_gt (hpos (proj u s) s)) hm
  exact Prod.ext (hfactor t u s hp hfac) rfl

theorem rooksAnchor_card {T S L : Type*} [DecidableEq L]
    (T₀ : Finset T) (S₀ : Finset S) (label : T × S → L)
    (hinj : Function.Injective label) :
    ((T₀ ×ˢ S₀).image label).card = T₀.card * S₀.card := by
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product]

end Fleet661

namespace Fleet661

-- Research-only arithmetic decoder for same-full-mask valuations.
theorem rooksFull_positive_even_iff (full agree : Bool) (v e : ℕ)
    (he : e = if full then 2 + 2*v else if agree then 1 + 2*v else 0) :
    (0 < e ∧ e % 2 = 0) ↔ full = true := by
  cases full <;> cases agree <;> simp_all

theorem rooksFull_disjoint_of_decoder {T L : Type*} [DecidableEq L]
    (decode : L → T) (labels : T → Finset L)
    (hdecode : ∀ t l, l ∈ labels t → decode l = t)
    {a b : T} (hne : a ≠ b) :
    Disjoint (labels a) (labels b) := by
  rw [Finset.disjoint_left]
  intro l ha hb
  exact hne ((hdecode a l ha).symm.trans (hdecode b l hb))

end Fleet661

namespace Fleet661

/-- Counts of even and odd numbers of unequal rows, with two equal choices per row. -/
def parityBlockCounts : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 =>
      let p := parityBlockCounts n
      (2*p.1+p.2, p.1+2*p.2)

theorem parityBlock_counts (n : ℕ) :
    (parityBlockCounts n).1 = (parityBlockCounts n).2 + 1 ∧
    (parityBlockCounts n).1 + (parityBlockCounts n).2 = 3^n := by
  induction n with
  | zero => simp [parityBlockCounts]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    simp only [parityBlockCounts, pow_succ]
    constructor <;> omega

theorem parityBlock_odd_count (n : ℕ) :
    2*(parityBlockCounts n).2+1 = 3^n := by
  obtain ⟨h₁,h₂⟩ := parityBlock_counts n
  omega

/-- Disjoint type families resolve the unordered type-pair ambiguity. -/
theorem parityBlock_ordered_type_decode {T : Type*} (A B : Set T)
    (hd : Disjoint A B) {a b c d : T}
    (ha : a ∈ A) (he : d ∈ B)
    (h : (a=c ∧ b=d) ∨ (a=d ∧ b=c)) : a=c ∧ b=d := by
  rcases h with h | h
  · exact h
  · have hbad : a ∈ B := h.1.symm ▸ he
    exact (Set.disjoint_left.mp hd ha hbad).elim

end Fleet661


namespace Fleet661

/-- An actual norm collision conserves each row's total valuation and forces bit changes. -/
theorem residualParity_row (a b c d x y : ℕ)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (h₁ : a+(1-x)=c+(1-y)) (h₂ : b+x=d+y) :
    a+b=c+d ∧ a≤c+1 ∧ c≤a+1 ∧ (x=y ↔ a=c) := by
  omega

/-- A newly chosen prime absent from the old common factor must divide its residual. -/
theorem residualParity_changed_prime {p f g r t : ℕ}
    (hp : Nat.Prime p) (hg : p ∣ g) (hf : ¬ p ∣ f)
    (h : f*r=g*t) : p ∣ r := by
  have hd : p ∣ f*r := by
    rw [h]
    obtain ⟨k,hk⟩ := hg
    refine ⟨k*t, ?_⟩
    rw [hk]
    ring
  exact (hp.dvd_mul.mp hd).resolve_left hf

/-- If signatures distinguish equal-label points, every fiber injects into the
powerset of the groups in which a fixed representative may change. -/
theorem residualParity_fiber_bound {X I L : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq L]
    (S : Finset X) (label : X → L) (sig : X → I → Bool)
    (bad : X → Finset I)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, label x=label y → sig x=sig y → x=y)
    (hbad : ∀ x ∈ S, ∀ y ∈ S, label x=label y →
      ∀ i, sig x i ≠ sig y i → i ∈ bad x)
    {x : X} (hx : x ∈ S) :
    (S.filter (fun y => label y=label x)).card ≤ 2^(bad x).card := by
  classical
  let D : X → Finset I := fun y => Finset.univ.filter (fun i => sig x i ≠ sig y i)
  calc
    _ ≤ (bad x).powerset.card := by
      apply Finset.card_le_card_of_injOn D
      · intro y hy
        apply Finset.mem_powerset.mpr
        intro i hi
        exact hbad x hx y (Finset.mem_filter.mp hy).1
          (Finset.mem_filter.mp hy).2.symm i (Finset.mem_filter.mp hi).2
      · intro y hy z hz heq
        apply hinj y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1
          ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hz).2.symm)
        funext i
        have he : (i ∈ D y) ↔ (i ∈ D z) := by rw [heq]
        have hd : (sig x i ≠ sig y i) ↔ (sig x i ≠ sig z i) := by
          simpa [D] using he
        cases hxv : sig x i <;> cases hyv : sig y i <;> cases hzv : sig z i <;>
          simp_all
    _ = _ := Finset.card_powerset _

/-- Uniform group budget gives the actual palette lower bound. -/
theorem residualParity_palette_bound {X I L : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq L]
    (S : Finset X) (label : X → L) (sig : X → I → Bool)
    (bad : X → Finset I) (b : ℕ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, label x=label y → sig x=sig y → x=y)
    (hbad : ∀ x ∈ S, ∀ y ∈ S, label x=label y →
      ∀ i, sig x i ≠ sig y i → i ∈ bad x)
    (hbudget : ∀ x ∈ S, (bad x).card ≤ b) :
    S.card ≤ 2^b * (S.image label).card := by
  classical
  refine Finset.card_le_mul_card_image S (2^b) ?_
  intro l hl
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
  exact (residualParity_fiber_bound S label sig bad hinj hbad hx).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hbudget x hx))

end Fleet661


namespace Fleet661

/-- The parity of a valuation identifies the unique one of two adjacent values. -/
theorem transversal_rounding_value (a v e : ℕ)
    (h₁ : a ≤ v) (h₂ : v ≤ a+1) (he : e ≤ 1) (hp : v % 2 = e) :
    v = e + 2*((a+1-e)/2) := by
  omega

/-- The count of extra factors after paying for dirty mismatch rows. -/
theorem transversal_double_budget (g z d b : ℕ) (hz : z ≤ g)
    (h : d+(g-z) ≤ g+b) : d ≤ z+b := by
  omega

/-- A zero row cannot be a common row. -/
theorem transversal_zero_forces_mismatch {I : Type*} (j i : I) (p q v : ℕ)
    (hcommon : i ≠ j → p ∣ v ∨ q ∣ v)
    (hp : ¬ p ∣ v) (hq : ¬ q ∣ v) : i=j := by
  by_contra h
  rcases hcommon h with hp' | hq'
  · exact hp hp'
  · exact hq hq'

/-- Fixed bits outside the double rows and the mismatch row give a finite capacity. -/
theorem transversal_group_capacity {X I : Type*} [DecidableEq I]
    (S : Finset X) (j : X → I) (bit : X → I → Bool)
    (C D : Finset I) (base : I → Bool)
    (hj : ∀ x ∈ S, j x ∈ C)
    (hfixed : ∀ x ∈ S, ∀ i, i ≠ j x → i ∉ D → bit x i = base i)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, j x = j y →
      (∀ i, i ≠ j x → bit x i = bit y i) → x=y) :
    S.card ≤ C.card * 2^D.card := by
  classical
  let mask : X → Finset I := fun x => D.filter (fun i => i ≠ j x ∧ bit x i = true)
  calc
    _ ≤ (C.product D.powerset).card := by
      apply Finset.card_le_card_of_injOn (fun x => (j x, mask x))
      · intro x hx
        exact Finset.mem_product.mpr ⟨hj x hx,
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      · intro x hx y hy h
        have hjxy : j x = j y := congrArg Prod.fst h
        have hmxy : mask x = mask y := congrArg Prod.snd h
        apply hinj x hx y hy hjxy
        intro i hi
        have hiy : i ≠ j y := by
          rw [← hjxy]
          exact hi
        by_cases hd : i ∈ D
        · have hm : (i ∈ mask x) ↔ (i ∈ mask y) := by rw [hmxy]
          have he : (bit x i = true) ↔ (bit y i = true) := by
            simpa [mask, hd, hi, hiy] using hm
          cases h₁ : bit x i <;> cases h₂ : bit y i <;> simp_all
        · exact (hfixed x hx i hi hd).trans (hfixed y hy i hiy hd).symm
    _ = C.card * D.powerset.card := Finset.card_product _ _
    _ = _ := by rw [Finset.card_powerset]

end Fleet661


namespace Fleet661

/-- One-group cross-transversal coupling is an exact norm identity. -/
theorem coupledTransversal_one_group (a b : ℤ) :
    (a+a)^2+(b-3*b)^2=4*(a^2+b^2) := by
  ring

/-- A fixed second mismatch pair preserves the variable-row norm identity. -/
theorem coupledTransversal_two_groups (t b : ℤ) :
    ((13*t-2*b)+(3*(-t)-2*(-8*t-b)))^2+
      ((26*t+b)+(2*(-t)+3*(-8*t-b)))^2=4*((13*t)^2+b^2) := by
  ring

/-- Moving the mismatch row between two equal normalized residual ratios
preserves the actual product label. -/
theorem coupledTransversal_transport (Q F p r d₁ d₂ : ℕ)
    (h₁ : d₁=Q*(F*r)*p) (h₂ : d₂=Q*(F*p)*r) : d₁=d₂ := by
  rw [h₁,h₂]
  ring

end Fleet661


namespace Fleet661

theorem context_mixed_target_forces_norm_eq (p q p' q' c l : ℝ)
    (hl : l ≠ 0) (hdisc : p' = l^2*q)
    (hconstant : p' = l*(p-c)) (hleading : q'-c = l*q) :
    q'=p := by
  have h : l*(l*q-(p-c)) = 0 := by
    linear_combination hconstant - hdisc
  rcases mul_eq_zero.mp h with h0 | h0
  · exact (hl h0).elim
  · linarith

theorem context_mixed_varying_target_ratio (p q p' q' c c' l : ℝ)
    (hl : l ≠ 0) (hdisc : p'*c' = l^2*c*q)
    (hconstant : p' = l*(p-c)) (hleading : q'-c' = l*q) :
    q'*c=p*c' := by
  have h : l*((p-c)*c'-l*c*q)=0 := by
    linear_combination hdisc - c'*hconstant
  rcases mul_eq_zero.mp h with h0 | h0
  · exact (hl h0).elim
  · linear_combination -h0 + c*hleading

end Fleet661


namespace Fleet661
theorem context_circle_eliminate (a b c d A B C D x y : ℝ)
    (h : a * (x^2+y^2) + b*x + c*y + d = 0)
    (h' : A * (x^2+y^2) + B*x + C*y + D = 0) :
    (a*B-A*b)*x + (a*C-A*c)*y + (a*D-A*d) = 0 := by
  linear_combination a*h' - A*h

theorem context_mixed_target_square (p q r l : ℝ)
    (hl : l ≠ 0) (hdisc : r = l^2*q) (hconstant : r = l*(p-4)) :
    r*q = (p-4)^2 := by
  have h : l * (l*q-(p-4)) = 0 := by
    linear_combination hconstant - hdisc
  have h' : l*q = p-4 := by
    rcases mul_eq_zero.mp h with h0 | h0
    · exact (hl h0).elim
    · linarith
  calc
    r*q = (l*q)^2 := by rw [hdisc]; ring
    _ = (p-4)^2 := by rw [h']
end Fleet661


namespace Fleet661
theorem context_product_component_dvd (p a b c d : ℤ)
    (hR : p ∣ a*c+b*d) (hI : p ∣ a*d-b*c) :
    p ∣ a*(c^2+d^2) ∧ p ∣ b*(c^2+d^2) ∧
    p ∣ c*(a^2+b^2) ∧ p ∣ d*(a^2+b^2) := by
  obtain ⟨u,hu⟩ := hR
  obtain ⟨v,hv⟩ := hI
  refine ⟨⟨c*u+d*v,?_⟩,⟨d*u-c*v,?_⟩,⟨a*u-b*v,?_⟩,⟨b*u+a*v,?_⟩⟩
  · linear_combination c*hu+d*hv
  · linear_combination d*hu-c*hv
  · linear_combination a*hu-b*hv
  · linear_combination b*hu+a*hv

theorem repeated_context_mixed_norm (a b c d : ℝ) :
    ((3*a-2*b+c-2*d)^2+(2*a+3*b+2*c+d)^2 - 8*(a^2+b^2)) =
    ((2*a-b+2*c-3*d)^2+(a+2*b+3*c+2*d)^2 - 8*(c^2+d^2)) := by
  ring
end Fleet661


namespace Fleet661

theorem fixedContextRank_circle_expansion (a b x y R : ℝ) :
    (x-a)^2+(y-b)^2=R ↔ x^2+y^2-2*(a*x+b*y)=R-a^2-b^2 := by
  constructor <;> intro h <;> nlinarith only [h]

theorem fixedContextRank_cancel_norm (a b x y : ℝ)
    (hn : x^2+y^2 ≠ 0)
    (hr : x^2+y^2=a*x+b*y) (hi : b*x=a*y) :
    x=a ∧ y=b := by
  have h₁ : x*(x-a)+y*(y-b)=0 := by nlinarith only [hr]
  have h₂ : x*(y-b)-y*(x-a)=0 := by nlinarith only [hi]
  have hx : (x^2+y^2)*(x-a)=0 := by
    linear_combination x*h₁-y*h₂
  have hy : (x^2+y^2)*(y-b)=0 := by
    linear_combination y*h₁+x*h₂
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)⟩

theorem fixedContextRank_first_diagonal (m e : ℕ)
    (hm : 0 < m) (he : e < 2 * m) :
    ∃ k l : ℕ, k < m ∧ l ≤ m ∧ e + k = m - 1 + l := by
  by_cases h : e ≤ m - 1
  · refine ⟨m - 1 - e, 0, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨0, e - (m - 1), ?_, ?_, ?_⟩ <;> omega

theorem fixedContextRank_second_diagonal (m e : ℕ)
    (hm : 0 < m) (he : e < 2 * m) :
    ∃ k l : ℕ, k ≤ m ∧ l < m ∧ e + k = m + l := by
  by_cases h : e ≤ m
  · refine ⟨m - e, 0, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨0, e - m, ?_, ?_, ?_⟩ <;> omega

end Fleet661


namespace Fleet661

theorem fixedContextRank_residual_product (x y a b : ℤ) :
    (x*a-y*b)^2+(x*b+y*a)^2=(x^2+y^2)*(a^2+b^2) := by
  ring

theorem fixedContextRank_changed_row_dvd (p F G R S : ℕ)
    (hp : Nat.Prime p) (hEq : F*R=G*S) (hG : p∣G) (hF : ¬p∣F) :
    p∣R := by
  have hd : p ∣ G*S := dvd_mul_of_dvd_left hG S
  rw [← hEq] at hd
  exact (hp.dvd_mul.mp hd).resolve_left hF

theorem fixedContextRank_norm_sum_bound (x y a b : ℝ) :
    (x+a)^2+(y+b)^2 ≤ 2*(x^2+y^2)+2*(a^2+b^2) := by
  nlinarith [sq_nonneg (x-a),sq_nonneg (y-b)]

theorem fixedContextRank_two_term_square (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

end Fleet661


namespace Fleet661

theorem independentContexts_norm_product (x y a b : ℤ) :
    (x*a-y*b)^2+(x*b+y*a)^2=(x^2+y^2)*(a^2+b^2) := by ring

theorem independentContexts_corner_exponents (m k l : ℕ)
    (hk : k ≤ 2*m) (hl : l ≤ 2*m) :
    min m (m+l) + min (2*m) (2*m-k) = 3*m-k ∧
    min (2*m) (2*m-l) + min m (m+k) = 3*m-l := by
  omega

theorem independentContexts_corner_decode (m k l k' l' : ℕ)
    (hk : k ≤ m) (hl : l ≤ m) (hk' : k' ≤ m) (hl' : l' ≤ m)
    (h₁ : 3*m-k = 3*m-k') (h₂ : 3*m-l = 3*m-l') :
    k=k' ∧ l=l' := by omega

theorem independentContexts_cancel_residual (a b r : ℕ)
    (hr : 0 < r) (h : a*r=b*r) : a=b := by
  exact mul_right_cancel₀ (Nat.ne_of_gt hr) h

end Fleet661


namespace Fleet661

theorem diagonalContext_min_sum (m k l : ℤ) :
    min k l + min (m-k) (m-l) = m - |k-l| := by
  rcases le_total k l with h | h
  · rw [min_eq_left h, min_eq_right (by omega : m-l ≤ m-k),
        abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, min_eq_left (by omega : m-k ≤ m-l),
        abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem shiftedDifference_skim (x y t X Y : ℝ)
    (hx : x < X) (hy : y < Y) :
    |x-y-t| < |X-y-t| ∨ |x-y-t| < |x-Y-t| := by
  by_cases h : 0 ≤ x-y-t
  · left
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ X-y-t)]
    linarith
  · right
    rw [abs_of_nonpos (by linarith : x-y-t ≤ 0),
        abs_of_nonpos (by linarith : x-Y-t ≤ 0)]
    linarith

theorem diagonalContext_circle_real_fiber (x y y' r : ℝ)
    (h : x^2+y^2=r) (h' : x^2+y'^2=r) :
    y=y' ∨ y= -y' := by
  have hm : (y-y')*(y+y')=0 := by nlinarith
  rcases mul_eq_zero.mp hm with hm | hm
  · left
    linarith
  · right
    linarith

theorem diagonalContext_norm_scale (Q R : ℝ) (m : ℕ)
    (hQ : 0 < Q) :
    Real.sqrt (Q^m*R) = Real.sqrt (Q^m)*Real.sqrt R := by
  exact Real.sqrt_mul (pow_nonneg hQ.le m) R

end Fleet661


namespace Fleet661

theorem maskSignature_sum (k l K L : ℤ) :
    (min l L - max k K) + (min k K - max l L) =
      -(|k-K| + |l-L|) := by
  rcases le_total k K with hk | hk <;> rcases le_total l L with hl | hl
  · rw [min_eq_left hl, max_eq_right hk, min_eq_left hk, max_eq_right hl,
        abs_of_nonpos (sub_nonpos.mpr hk), abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · rw [min_eq_right hl, max_eq_right hk, min_eq_left hk, max_eq_left hl,
        abs_of_nonpos (sub_nonpos.mpr hk), abs_of_nonneg (sub_nonneg.mpr hl)]
    ring
  · rw [min_eq_left hl, max_eq_left hk, min_eq_right hk, max_eq_right hl,
        abs_of_nonneg (sub_nonneg.mpr hk), abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · rw [min_eq_right hl, max_eq_left hk, min_eq_right hk, max_eq_left hl,
        abs_of_nonneg (sub_nonneg.mpr hk), abs_of_nonneg (sub_nonneg.mpr hl)]
    ring

theorem maskSignature_diff (k l K L : ℤ) :
    (min l L - max k K) - (min k K - max l L) = (l-k)+(L-K) := by
  rcases le_total k K with hk | hk <;> rcases le_total l L with hl | hl
  · rw [min_eq_left hl, max_eq_right hk, min_eq_left hk, max_eq_right hl]
    ring
  · rw [min_eq_right hl, max_eq_right hk, min_eq_left hk, max_eq_left hl]
    ring
  · rw [min_eq_left hl, max_eq_left hk, min_eq_right hk, max_eq_right hl]
    ring
  · rw [min_eq_right hl, max_eq_left hk, min_eq_right hk, max_eq_left hl]
    ring

theorem maskSignature_strict_ne_equal (x y e f : ℤ)
    (h : x+y ≤ -2) (he : 0 ≤ e+f) : (x,y) ≠ (e,f) := by
  intro hEq
  have h₁ := congrArg Prod.fst hEq
  have h₂ := congrArg Prod.snd hEq
  change x = e at h₁
  change y = f at h₂
  omega

theorem maskSignature_triangle (a b X Y : ℤ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hs : X+Y ≤ a+b-2) :
    ∃ k K l L : ℤ, 0 ≤ k ∧ k < K ∧ K ≤ a ∧ 0 ≤ l ∧ l < L ∧ L ≤ b ∧
      l-K = X-a ∧ k-L = Y-b := by
  refine ⟨min Y (a-1), a-X+min X (b-1), min X (b-1), b-Y+min Y (a-1), ?_⟩
  rcases le_total X (b-1) with hX | hX <;> rcases le_total Y (a-1) with hY | hY
  · simp only [min_eq_left hX, min_eq_left hY]
    omega
  · simp only [min_eq_left hX, min_eq_right hY]
    omega
  · simp only [min_eq_right hX, min_eq_left hY]
    omega
  · simp only [min_eq_right hX, min_eq_right hY]
    omega

end Fleet661


namespace Fleet661

/-- Actual Cartesian mixed squared norm in opposite Gaussian ideals. -/
theorem productResidue_norm_expansion (a b x y u v : ℤ) :
    ((a*x-b*y)-(a*u+b*v))^2+((a*y+b*x)-(a*v-b*u))^2 =
      (a^2+b^2)*(x^2+y^2+u^2+v^2)-
      2*((a^2-b^2)*(x*u+y*v)-2*a*b*(y*u-x*v)) := by
  ring

/-- Coordinates of the explicit conjugate-ideal divisibility witness. -/
theorem productResidue_congruence_coordinates (a b t x y : ℤ) :
    (a^2+b^2)*t-((a^2-b^2)*x-2*a*b*y) =
      a*(a*t-a*x+b*y)+b*(b*t+a*y+b*x) ∧
    (a^2-b^2)*y+2*a*b*x =
      a*(b*t+a*y+b*x)-b*(a*t-a*x+b*y) := by
  constructor <;> ring

/-- A sum and product recover an unordered integer norm pair. -/
theorem productResidue_sum_product (r s r' s' : ℤ)
    (hs : r+s=r'+s') (hp : r*s=r'*s') :
    (r=r' ∧ s=s') ∨ (r=s' ∧ s=r') := by
  have hz : (r-r')*(r-s')=0 := by
    linear_combination r*hs-hp
  rcases mul_eq_zero.mp hz with hz | hz
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-- Nonzero quotient norm gives the ideal's Euclidean spacing. -/
theorem productResidue_spacing (a b u v : ℤ) (h : 1≤u^2+v^2) :
    a^2+b^2 ≤ (a*u+b*v)^2+(a*v-b*u)^2 := by
  calc
    a^2+b^2 = (a^2+b^2)*1 := by ring
    _ ≤ (a^2+b^2)*(u^2+v^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Equality of the three homogeneous quadratic coefficients recovers the cell data. -/
theorem productResidue_coeff_decode (L L' x x' y y' : ℤ)
    (ha : L+2*x=L'+2*x') (hb : L-2*x=L'-2*x')
    (hc : -4*y= -4*y') : L=L' ∧ x=x' ∧ y=y' := by
  omega

/-- The real-product branch scales the whole attained label. -/
theorem productResidue_central_scale (L x a b : ℤ) :
    L*(a^2+b^2)+2*x*(a^2+b^2)=(L+2*x)*(a^2+b^2) := by
  ring

end Fleet661

namespace Fleet661

theorem reciprocalProjection_norm (x y : ℤ) :
    (x + y)^2 + (x - y)^2 = 2 * (x^2 + y^2) := by ring

theorem reciprocalProjection_sameU (x y x' y' : ℤ)
    (hu : x + y = x' + y')
    (hn : x^2 + y^2 = x'^2 + y'^2) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have hv : (x - y)^2 = (x' - y')^2 := by
    have h1 := reciprocalProjection_norm x y
    have h2 := reciprocalProjection_norm x' y'
    rw [hu, hn] at h1
    linarith only [h1, h2]
  have hf : ((x - y) - (x' - y')) * ((x - y) + (x' - y')) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hf with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem reciprocalProjection_digit_unique (m u v k : ℤ)
    (hm : 5 ≤ m) (hu : -2 ≤ u ∧ u ≤ 2) (hv : -2 ≤ v ∧ v ≤ 2)
    (h : u - v = m*k) : u = v := by
  by_cases hk : k = 0
  · simp [hk] at h
    linarith
  · have hsign : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hsign with hk' | hk'
    · nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ -1-k by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ k-1 by omega)]

theorem reciprocalProjection_binaryNorm (x y : ℤ)
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    x^2+y^2 = 0 ∨ x^2+y^2 = 1 ∨ x^2+y^2 = 2 := by
  have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy' : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> norm_num

end Fleet661

namespace Fleet661

theorem reciprocalAnchor_dot_det_identity (a b x y : ℤ) :
    (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by
  ring

theorem reciprocalAnchor_det_sign (a b x y u v : ℤ)
    (hd : a*x+b*y = a*u+b*v)
    (hn : x^2+y^2 = u^2+v^2) :
    a*y-b*x = a*v-b*u ∨ a*y-b*x = -(a*v-b*u) := by
  have h1 := reciprocalAnchor_dot_det_identity a b x y
  have h2 := reciprocalAnchor_dot_det_identity a b u v
  rw [hd, hn] at h1
  have hs : (a*y-b*x)^2 = (a*v-b*u)^2 := by linarith
  have hf : ((a*y-b*x)-(a*v-b*u))*((a*y-b*x)+(a*v-b*u)) = 0 := by
    calc
      _ = (a*y-b*x)^2 - (a*v-b*u)^2 := by ring
      _ = 0 := by rw [hs, sub_self]
  rcases mul_eq_zero.mp hf with h | h
  · left
    linarith
  · right
    linarith

theorem reciprocalAnchor_dot_det_injective (a b x y u v : ℤ)
    (ha : a^2+b^2 ≠ 0)
    (hd : a*x+b*y = a*u+b*v)
    (ht : a*y-b*x = a*v-b*u) : x = u ∧ y = v := by
  have hx : (a^2+b^2)*(x-u) = 0 := by
    calc
      _ = a*((a*x+b*y)-(a*u+b*v))-b*((a*y-b*x)-(a*v-b*u)) := by ring
      _ = 0 := by simp [hd, ht]
  have hy : (a^2+b^2)*(y-v) = 0 := by
    calc
      _ = b*((a*x+b*y)-(a*u+b*v))+a*((a*y-b*x)-(a*v-b*u)) := by ring
      _ = 0 := by simp [hd, ht]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left ha),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left ha)⟩

theorem reciprocalAnchor_actual_resonance :
    (-263 : ℤ)^2 + (-553)^2 = (-433)^2 + (-433)^2 := by
  norm_num

end Fleet661

namespace Fleet661

/-- The three-term AP gives a genuine cross-distance resonance. -/
theorem reciprocalAP_actual_norm (q t : ℤ) :
    (2*q*t)^2+(q^2-t^2)^2=(q^2+t^2)^2 := by ring

/-- The AP coefficient row relation is an exact integer equality. -/
theorem reciprocalAP_row_relation (p q r W : ℤ) (h : p+r=2*q) :
    W*r-2*W*q+W*p=0 := by linear_combination W*h

end Fleet661

namespace Fleet661

/-- Partial fractions behind the exact shared-affine residue criterion. -/
theorem sharedAffine_partial_fraction (z a b : ℚ)
    (ha : z+a ≠ 0) (hb : z+b ≠ 0) (hab : b-a ≠ 0) :
    1/((z+a)*(z+b)) = (1/(z+a)-1/(z+b))/(b-a) := by
  field_simp [ha, hb, hab]
  ring

/-- A strict modulus bound excludes a nonzero integer congruence. -/
theorem sharedAffine_small_multiple (p x k : ℤ) (hp : 0 < p)
    (hx : -p < x ∧ x < p) (h : x=p*k) : x=0 := by
  by_cases hk : k=0
  · simp [hk] at h
    exact h
  · have hs : k≤ -1 ∨ 1≤k := by omega
    rcases hs with hn | hn
    · nlinarith [mul_nonneg (show 0≤p by omega) (show 0≤ -1-k by omega)]
    · nlinarith [mul_nonneg (show 0≤p by omega) (show 0≤ k-1 by omega)]

/-- Fourth-root factorization for a polynomial phase quotient. -/
theorem sharedAffine_phase_factor (P H : ℂ) :
    P^4-H^4=(P-H)*(P+H)*(P^2+H^2) := by ring

/-- Actual polynomial norm identity for offsets 0, 1, 2, 3, 4. -/
theorem sharedAffine_resonance_1 (q t : ℤ) :
    let w0 := (q+1*t)*(q+2*t)*(q+3*t)*(q+4*t)
    let w1 := q*(q+2*t)*(q+3*t)*(q+4*t)
    let w2 := q*(q+1*t)*(q+3*t)*(q+4*t)
    let w3 := q*(q+1*t)*(q+2*t)*(q+4*t)
    let w4 := q*(q+1*t)*(q+2*t)*(q+3*t)
    (w0+(-w2)+w4)^2+(w1+(-w3))^2=(w0+(-w4))^2+(w1+(-w2)+w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 6. -/
theorem sharedAffine_resonance_2 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+6*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)
    (w0+(-w2)+w4)^2+(w1+(-w3))^2=(w0+(-w4))^2+(w1+(-w2)+w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 6. -/
theorem sharedAffine_resonance_3 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+6*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)
    (w0+(-w2))^2+(w1+(-w3)+w4)^2=(w0+(-w1)+w2+(-w4))^2+(w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 6. -/
theorem sharedAffine_resonance_4 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+6*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)
    (w0+(-w2)+w3+(-w4))^2+(w1)^2=(w0+(-w1)+w3)^2+(w2+(-w4))^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 1, 3, 4, 6, 7. -/
theorem sharedAffine_resonance_5 (q t : ℤ) :
    let w0 := (q+1*t)*(q+3*t)*(q+4*t)*(q+6*t)*(q+7*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)*(q+7*t)
    let w2 := q*(q+1*t)*(q+4*t)*(q+6*t)*(q+7*t)
    let w3 := q*(q+1*t)*(q+3*t)*(q+6*t)*(q+7*t)
    let w4 := q*(q+1*t)*(q+3*t)*(q+4*t)*(q+7*t)
    let w5 := q*(q+1*t)*(q+3*t)*(q+4*t)*(q+6*t)
    (w0+(-w2)+(-w3)+w5)^2+(w1+w4)^2=(w0+(-w1)+w2+w3+(-w4)+w5)^2+(0)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 5, 8. -/
theorem sharedAffine_resonance_6 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+8*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+8*t)
    let w5 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)
    (w0+w3+(-w4)+w5)^2+(w1+(-w2))^2=(w0+w1+(-w4)+(-w5))^2+(w2+w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 5, 6, 8. -/
theorem sharedAffine_resonance_7 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w1 := q*(q+3*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w2 := q*(q+2*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)*(q+8*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+8*t)
    let w5 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+6*t)
    (w0+(-w2))^2+(w1+(-w3)+w4+(-w5))^2=(w0+(-w1)+w2+(-w4))^2+(w3+(-w5))^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 3, 4, 5, 6, 9. -/
theorem sharedAffine_resonance_8 (q t : ℤ) :
    let w0 := (q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+9*t)
    let w1 := q*(q+4*t)*(q+5*t)*(q+6*t)*(q+9*t)
    let w2 := q*(q+3*t)*(q+5*t)*(q+6*t)*(q+9*t)
    let w3 := q*(q+3*t)*(q+4*t)*(q+6*t)*(q+9*t)
    let w4 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+9*t)
    let w5 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)
    (w0+(-w2))^2+(w1+(-w3)+w4+(-w5))^2=(w0+(-w1)+w2+(-w4))^2+(w3+(-w5))^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 5, 6, 8. -/
theorem sharedAffine_resonance_9 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)*(q+8*t)
    let w5 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w6 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)
    (w0+(-w1)+w2+(-w3)+w4+(-w5)+w6)^2+(0)^2=(w0+(-w2)+w4+(-w6))^2+(w1+(-w3)+w5)^2 := by
  dsimp
  ring

end Fleet661

namespace Fleet661

/-- Exact norm difference for two disjoint blocks with a common phase. -/
theorem sharedPhase_actual_transport_delta (P a b p q : ℤ) :
    ((a*p*q+P*q)^2+(b*p*q-P*p)^2) -
    ((a*p*q+P*p)^2+(-b*p*q-P*q)^2) =
      2*P*p*q*(a*(q-p)-b*(p+q)) := by ring

/-- The matching slope condition gives equality of attained squared norms. -/
theorem sharedPhase_actual_transport (P a b p q : ℤ)
    (h : a*(q-p)=b*(p+q)) :
    (a*p*q+P*q)^2+(b*p*q-P*p)^2 =
    (a*p*q+P*p)^2+(-b*p*q-P*q)^2 := by
  have hd := sharedPhase_actual_transport_delta P a b p q
  rw [h, sub_self, mul_zero] at hd
  exact sub_eq_zero.mp hd

/-- A finite shared rotation has the fourth-power factor from each local unit. -/
theorem sharedPhase_fourth_local_factor (x y u : ℂ) (hu : u^4=1) :
    y^4-x^4=(y-u*x)*(y^3+y^2*(u*x)+y*(u*x)^2+(u*x)^3) := by
  calc
    y^4-x^4 = y^4-(u*x)^4 := by rw [mul_pow, hu, one_mul]
    _ = _ := by ring

/-- The strict CRT direction budget forces the reduced ratio to be a sign. -/
theorem sharedPhase_direction_sign (p r s k : ℤ) (hp : 0<p)
    (hsmall : -p < r^2-s^2 ∧ r^2-s^2 < p)
    (h : r^2-s^2=p*k) : r=s ∨ r= -s := by
  have hz := sharedAffine_small_multiple p (r^2-s^2) k hp hsmall h
  have hf : (r-s)*(r+s)=0 := by
    calc
      (r-s)*(r+s)=r^2-s^2 := by ring
      _=0 := hz
  rcases mul_eq_zero.mp hf with hf | hf
  · left
    omega
  · right
    omega

/-- Adding an unchanged block preserves a norm equality exactly under orthogonality. -/
theorem sharedPhase_unchanged_delta (x y u v a b : ℤ) :
    (x+a)^2+(y+b)^2-((u+a)^2+(v+b)^2) =
      x^2+y^2-(u^2+v^2)+2*(a*(x-u)+b*(y-v)) := by ring

end Fleet661


namespace Fleet661ScopedObliqueTransport

/-- The base equality survives all shared shifts along the perpendicular. -/
theorem transportedNorm (u v w t : ℝ) (h : w*(u-v)=2*u*v) :
    (u+v+t*(u-v))^2+(w+t*(u+v))^2 =
    (t*(u-v))^2+(u-v+w+t*(u+v))^2 := by
  linear_combination -2*h

/-- Equal norms and projections give exact norm transport. -/
theorem equalNormProjection (x y a b c d t : ℝ)
    (hn : x^2+y^2=a^2+b^2) (hp : x*c+y*d=a*c+b*d) :
    (x+t*c)^2+(y+t*d)^2=(a+t*c)^2+(b+t*d)^2 := by
  linear_combination hn + 2*t*hp

/-- The only possible collision along one line, aside from equality. -/
theorem scalarCollision (x y c d s t : ℝ)
    (h : (x+s*c)^2+(y+s*d)^2=(x+t*c)^2+(y+t*d)^2) :
    s=t ∨ (s+t)*(c^2+d^2)=-2*(x*c+y*d) := by
  have hf : (s-t)*((s+t)*(c^2+d^2)+2*(x*c+y*d))=0 := by
    linear_combination h
  rcases mul_eq_zero.mp hf with hst | hst
  · left
    linarith
  · right
    linarith

/-- Rational-rotation comparison preserves the shared row length. -/
theorem rotatedLength (a b : ℤ) :
    (3*a-4*b)^2+(4*a+3*b)^2=(5*a)^2+(5*b)^2 := by
  ring

end Fleet661ScopedObliqueTransport


namespace Fleet661ScopedTwoAxes

/-- Exact orthogonal decomposition without introducing denominators. -/
theorem orthogonalDecomposition (a b x y s t : ℝ) :
    (a^2+b^2)*((x+s*a-t*b)^2+(y+s*b+t*a)^2) =
    (a*x+b*y+s*(a^2+b^2))^2+(-b*x+a*y+t*(a^2+b^2))^2 := by
  ring

/-- After separating rational denominators, a square equality factors. -/
theorem shiftedSquareCollision (a s t : ℝ)
    (h : (a+s)^2=(a+t)^2) : s=t ∨ s+t= -2*a := by
  have hf : (s-t)*(2*a+s+t)=0 := by
    linear_combination h
  rcases mul_eq_zero.mp hf with hst | hst
  · left
    linarith
  · right
    linarith

/-- A rational denominator separation reduces a small integer to zero. -/
theorem smallInteger (a : ℤ) (h : |a| < 1) : a=0 := by
  have h' := abs_lt.mp h
  omega

end Fleet661ScopedTwoAxes


namespace Fleet661ScopedUnitBlocks

/-- Product of Gaussian coordinates multiplies squared norm. -/
theorem gaussianNormProduct (a b c d : ℤ) :
    (a*c-b*d)^2+(a*d+b*c)^2=(a^2+b^2)*(c^2+d^2) := by
  ring

/-- Clearing one unit denominator leaves the exact lower-row residual. -/
theorem clearedUnitDifference (x y p a b c d : ℤ) :
    let q := x^2+y^2
    (p*(x^2-y^2)+q*a)^2+(2*p*x*y+q*b)^2-
      ((p*(x^2-y^2)+q*c)^2+(2*p*x*y+q*d)^2) =
      q*(q*(a^2+b^2-c^2-d^2)+2*p*((x^2-y^2)*(a-c)+2*x*y*(b-d))) := by
  dsimp
  ring

/-- Compare the actual upper-row norm with a lower-only displacement. -/
theorem clearedUnitVsLower (x y p a b c d : ℤ) :
    let q := x^2+y^2
    (p*(x^2-y^2)+q*a)^2+(2*p*x*y+q*b)^2-
      ((q*c)^2+(q*d)^2) =
      q*(q*(p^2+a^2+b^2-c^2-d^2)+2*p*((x^2-y^2)*a+2*x*y*b)) := by
  dsimp
  ring

/-- Divisibility of both Gaussian projections implies norm divisibility. -/
theorem projectionNormDvd (x y a b q k l : ℤ)
    (hq : q=x^2+y^2) (hn : q≠0)
    (h1 : x*a+y*b=q*k) (h2 : x*b-y*a=q*l) :
    q ∣ a^2+b^2 := by
  refine ⟨k^2+l^2, ?_⟩
  have h : q*(a^2+b^2)=q*(q*(k^2+l^2)) := by
    calc
      q*(a^2+b^2) = (x*a+y*b)^2+(x*b-y*a)^2 := by rw [hq]; ring
      _ = q*(q*(k^2+l^2)) := by rw [h1,h2]; ring
  exact mul_left_cancel₀ hn h

/-- A nonnegative multiple strictly below its positive divisor is zero. -/
theorem smallNormMultiple (q m k : ℤ) (hq : 0 < q)
    (hm : 0 ≤ m) (hsmall : m < q) (h : m = q * k) : m = 0 := by
  by_cases hk : k ≤ 0
  · have hz : q * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq) hk
    omega
  · have hk' : 1 ≤ k := by omega
    have hz : q * 1 ≤ q * k := mul_le_mul_of_nonneg_left hk' (le_of_lt hq)
    omega

end Fleet661ScopedUnitBlocks


namespace Fleet661GaussianContent

theorem diagonal_difference_factor (c R x y u v : ℤ) :
    (c + R*x)^2 + (R*y)^2 - ((c + R*u)^2 + (R*v)^2) =
      R * (2*c*(x-u) + R*(x^2+y^2-u^2-v^2)) := by
  ring

theorem common_scalar_norm (D x y : ℤ) :
    (D*x)^2 + (D*y)^2 = D^2*(x^2+y^2) := by
  ring

theorem fixed_horizontal_vertical_square (x y v : ℤ)
    (h : x^2+y^2 = x^2+v^2) : y = v ∨ y = -v := by
  have hz : (y-v)*(y+v)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; omega
  · right; omega

theorem same_anchor_vertical (a b d : ℤ) (ha : a ≠ 0)
    (h : a*b = a*d) : b=d := by
  have hz : a*(b-d)=0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact (ha h1).elim
  · omega

theorem paired_anchor_divides_step (d c R x : ℤ)
    (h1 : d ∣ c+R*x) (h2 : d ∣ c+R*(x+1)) : d ∣ R := by
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  refine ⟨b-a, ?_⟩
  calc
    R = (c+R*(x+1))-(c+R*x) := by ring
    _ = d*b-d*a := by rw [ha, hb]
    _ = d*(b-a) := by ring

theorem two_row_gram_expansion (a b x y u v : ℤ) :
    (a*x+b*u)^2 + (a*y+b*v)^2 =
      a^2*(x^2+y^2) + b^2*(u^2+v^2) + 2*a*b*(x*u+y*v) := by
  ring

end Fleet661GaussianContent


namespace Fleet661SparseDiagonal
theorem normalized_affine_square (c R S X Y : ℤ) :
    (c*S+R*X)^2+(R*Y)^2 =
      (c*S)^2+R*(2*c*S*X)+R^2*(X^2+Y^2) := by ring

theorem affine_square_congruence_witness (c R S X Y : ℤ) :
    R^2 ∣ ((c*S+R*X)^2+(R*Y)^2)-((c*S)^2+R*(2*c*S*X)) := by
  refine ⟨X^2+Y^2, ?_⟩
  ring

theorem local_diagonal_difference (c R x y u v : ℤ) :
    (c+R*x)^2+(R*y)^2-((c+R*u)^2+(R*v)^2) =
      R*(2*c*(x-u))+R^2*(x^2+y^2-u^2-v^2) := by ring

theorem scalar_vertical_two (X Y Z : ℤ)
    (h : X^2+Y^2=X^2+Z^2) : Y=Z ∨ Y= -Z := by
  have hz : (Y-Z)*(Y+Z)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; omega
  · right; omega
end Fleet661SparseDiagonal


namespace Fleet661ScopedCompactSecants

/-- The cancellation factor is the full length multiplier, not just the modulus. -/
theorem secantIdentity (r a b x y g u v : ℤ) :
    (a+r*(x+g*u))^2+(b+r*(y+g*v))^2-
      ((a+r*x)^2+(b+r*y)^2) =
      r*g*(2*(a*u+b*v)+r*(2*(x*u+y*v)+g*(u^2+v^2))) := by
  ring

/-- An equal norm secant forces the primitive-direction dot-product condition. -/
theorem secantDividesTwiceDot (r a b x y g u v : ℤ)
    (hr : r ≠ 0) (hg : g ≠ 0)
    (h : (a+r*(x+g*u))^2+(b+r*(y+g*v))^2 =
      (a+r*x)^2+(b+r*y)^2) : r ∣ 2*(a*u+b*v) := by
  have he : r*g*(2*(a*u+b*v)+r*(2*(x*u+y*v)+g*(u^2+v^2))) = 0 := by
    rw [← secantIdentity, h, sub_self]
  have hh := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hr hg)
  refine ⟨-(2*(x*u+y*v)+g*(u^2+v^2)), ?_⟩
  linear_combination hh

/-- A Bezout certificate for oddness removes the factor two. -/
theorem secantDotFromBezout (r z s t : ℤ)
    (hbez : 2*s+r*t = 1) (h : r ∣ 2*z) : r ∣ z := by
  obtain ⟨w,hw⟩ := h
  refine ⟨s*w+t*z, ?_⟩
  calc
    z = (2*s+r*t)*z := by rw [hbez, one_mul]
    _ = s*(2*z)+r*t*z := by ring
    _ = r*(s*w+t*z) := by rw [hw]; ring

/-- A common circle has at most two parameters on any nonconstant line. -/
theorem lineParameterCollision (x y u v s t : ℝ)
    (h : (x+s*u)^2+(y+s*v)^2=(x+t*u)^2+(y+t*v)^2)
    (hst : s ≠ t) : (s+t)*(u^2+v^2) = -2*(x*u+y*v) := by
  have hf : (s-t)*((s+t)*(u^2+v^2)+2*(x*u+y*v)) = 0 := by
    linear_combination h
  have hh := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hst)
  linear_combination hh

/-- Determinant divisibility from two linear congruence certificates and Bezout. -/
theorem detDivides (r a b u v x y s t w : ℤ)
    (hbez : s*a+t*b+r*w=1)
    (h1 : r ∣ a*u+b*v) (h2 : r ∣ a*x+b*y) : r ∣ u*y-v*x := by
  obtain ⟨j,hj⟩ := h1
  obtain ⟨k,hk⟩ := h2
  refine ⟨s*(j*y-k*v)+t*(u*k-x*j)+w*(u*y-v*x), ?_⟩
  calc
    u*y-v*x = (s*a+t*b+r*w)*(u*y-v*x) := by rw [hbez, one_mul]
    _ = s*((a*u+b*v)*y-(a*x+b*y)*v)+
        t*(u*(a*x+b*y)-x*(a*u+b*v))+r*w*(u*y-v*x) := by ring
    _ = r*(s*(j*y-k*v)+t*(u*k-x*j)+w*(u*y-v*x)) := by rw [hj,hk]; ring

end Fleet661ScopedCompactSecants



namespace Erdos661BiaxialResearch

theorem primitive_secant_cancel (x y u v T g : ℤ)
    (hT : T ≠ 0) (hg : g ≠ 0)
    (h : (x + T*g*u)^2 + (y + T*g*v)^2 = x^2 + y^2) :
    2*(x*u+y*v) + T*g*(u^2+v^2) = 0 := by
  have he : (T*g)*(2*(x*u+y*v) + T*g*(u^2+v^2)) = 0 := by
    calc
      _ = (x + T*g*u)^2 + (y + T*g*v)^2 - (x^2 + y^2) := by ring
      _ = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hT hg)

theorem cancel_two_with_bezout (T d k a b : ℤ)
    (hab : a*T+b*2=1) (hk : 2*d=T*k) : T ∣ d := by
  refine ⟨a*d+b*k, ?_⟩
  calc
    d = (a*T+b*2)*d := by rw [hab]; ring
    _ = a*T*d+b*(2*d) := by ring
    _ = T*(a*d+b*k) := by rw [hk]; ring

theorem equal_norm_transported_pair (x y u v j : ℤ)
    (h : x*u+y*v=0) :
    (x+j*u)^2+(y+j*v)^2=(x-j*u)^2+(y-j*v)^2 := by
  calc
    _ = (x-j*u)^2+(y-j*v)^2+4*j*(x*u+y*v) := by ring
    _ = _ := by rw [h]; ring

end Erdos661BiaxialResearch



namespace Erdos661CircleFiberResearch

def detRows (a b c d e f g h i : ℤ) : ℤ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem ellipse_det_identity (rx ry alpha beta s₁ t₁ s₂ t₂ s₃ t₃ : ℤ)
    (h₁ : rx^2*s₁^2+ry^2*t₁^2 = -2*alpha*s₁-2*beta*t₁)
    (h₂ : rx^2*s₂^2+ry^2*t₂^2 = -2*alpha*s₂-2*beta*t₂)
    (h₃ : rx^2*s₃^2+ry^2*t₃^2 = -2*alpha*s₃-2*beta*t₃) :
    rx^2*detRows s₁ t₁ (s₁^2) s₂ t₂ (s₂^2) s₃ t₃ (s₃^2) +
      ry^2*detRows s₁ t₁ (t₁^2) s₂ t₂ (t₂^2) s₃ t₃ (t₃^2) = 0 := by
  calc
    _ = detRows s₁ t₁ (rx^2*s₁^2+ry^2*t₁^2)
          s₂ t₂ (rx^2*s₂^2+ry^2*t₂^2)
          s₃ t₃ (rx^2*s₃^2+ry^2*t₃^2) := by unfold detRows; ring
    _ = detRows s₁ t₁ (-2*alpha*s₁-2*beta*t₁)
          s₂ t₂ (-2*alpha*s₂-2*beta*t₂)
          s₃ t₃ (-2*alpha*s₃-2*beta*t₃) := by rw [h₁,h₂,h₃]
    _ = 0 := by unfold detRows; ring

theorem rectangle_factor (d : ℝ) (hd : 0 ≤ d) :
    27*(1+d)^2*(1-d) ≤ 32 := by
  have h : 0 ≤ (3*d-1)^2*(3*d+5) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  calc
    27*(1+d)^2*(1-d) = 32-(3*d-1)^2*(3*d+5) := by ring
    _ ≤ 32 := by linarith

theorem shell_reflection_symm (x y u v a b : ℤ) :
    (x+u-a)^2+(y+v-b)^2 = (u+x-a)^2+(v+y-b)^2 := by ring

end Erdos661CircleFiberResearch



namespace Fleet661PadicChord

theorem step_cancel (x y u v s : ℤ) (hs : s ≠ 0)
    (h : (x+s*u)^2+(y+s*v)^2=x^2+y^2) :
    2*(x*u+y*v)+s*(u^2+v^2)=0 := by
  have hzero : s*(2*(x*u+y*v)+s*(u^2+v^2))=0 := by
    calc
      _ = (x+s*u)^2+(y+s*v)^2-(x^2+y^2) := by ring
      _ = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp hzero).resolve_left hs

theorem chord_factor (x y u v s : ℤ)
    (h : 2*(x*u+y*v)+s*(u^2+v^2)=0) :
    (u^2+v^2)*(4*x^2-s^2*(u^2+v^2)-4*s*y*v)=4*(x^2+y^2)*v^2 := by
  linear_combination (2*(x*u+y*v)-s*(u^2+v^2)-4*y*v)*h

theorem quotient_norm_dvd (x y u v s d a b : ℤ)
    (h : 2*(x*u+y*v)+s*(u^2+v^2)=0)
    (hn : d ∣ x^2+y^2)
    (hbez : a*(4*x^2-s^2*(u^2+v^2)-4*s*y*v)+b*d=1) :
    d ∣ u^2+v^2 := by
  obtain ⟨q,hq⟩ := hn
  refine ⟨4*a*q*v^2+b*(u^2+v^2), ?_⟩
  calc
    u^2+v^2 = (a*(4*x^2-s^2*(u^2+v^2)-4*s*y*v)+b*d)*(u^2+v^2) := by
      rw [hbez, one_mul]
    _ = a*((u^2+v^2)*(4*x^2-s^2*(u^2+v^2)-4*s*y*v))+b*d*(u^2+v^2) := by ring
    _ = d*(4*a*q*v^2+b*(u^2+v^2)) := by
      rw [chord_factor x y u v s h, hq]
      ring

theorem same_residue_chord_cube (x y u v p a b : ℤ)
    (hp : p ≠ 0) (hn : p ∣ x^2+y^2)
    (hbez : a*(4*x^2)+b*p=1)
    (heq : (x+p*u)^2+(y+p*v)^2=x^2+y^2) :
    p^3 ∣ (p*u)^2+(p*v)^2 := by
  have hb : a*(4*x^2-p^2*(u^2+v^2)-4*p*y*v)+
      (b+a*(p*(u^2+v^2)+4*y*v))*p=1 := by
    calc
      _ = a*(4*x^2)+b*p := by ring
      _ = 1 := hbez
  obtain ⟨w,hw⟩ := quotient_norm_dvd x y u v p p a
    (b+a*(p*(u^2+v^2)+4*y*v)) (step_cancel x y u v p hp heq) hn hb
  refine ⟨w, ?_⟩
  calc
    (p*u)^2+(p*v)^2 = p^2*(u^2+v^2) := by ring
    _ = p^3*w := by rw [hw]; ring

theorem two_nonzero_group_cost (a b : ℤ) :
    2*(3*a*(a-1)+3*b*(b-1))-3*(a+b)*(a+b-2)=3*(a-b)^2 := by
  ring

theorem mixed_residue_cost (a b : ℤ) :
    2*(2*a*(a-1)+3*b*(b-1)+2*a*b)-3*(a+b)*(a+b-2)=
      (a-b)^2+2*b^2+2*a := by
  ring

theorem mixed_residue_cost_lower (a b : ℤ) (ha : 0 ≤ a) :
    3*(a+b)*(a+b-2) ≤ 2*(2*a*(a-1)+3*b*(b-1)+2*a*b) := by
  have hh := mixed_residue_cost a b
  nlinarith [sq_nonneg (a-b), sq_nonneg b]

end Fleet661PadicChord


namespace W32RadialSupport

-- Research-only elementary interfaces; not yet compiled.
theorem equal_real_unit_imaginary (x y z : ℝ)
    (h₁ : x^2 + y^2 = 1) (h₂ : x^2 + z^2 = 1) :
    y = z ∨ y = -z := by
  have h : (y-z)*(y+z) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

theorem rectangle_radius (Q P T a b R : ℝ)
    (hQ : 0 < Q) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : Q ≤ 2*a*P) (h₂ : Q ≤ 2*b*T)
    (h₃ : P*T ≤ Q) (h₄ : a*b ≤ R) :
    Q ≤ 4*R := by
  have hab : 0 ≤ a*b := mul_nonneg ha hb
  have hap : 0 ≤ 2*a*P := mul_nonneg (mul_nonneg (by norm_num) ha) hP
  have hh : Q*Q ≤ (2*a*P)*(2*b*T) :=
    (mul_le_mul_of_nonneg_right h₁ hQ.le).trans (mul_le_mul_of_nonneg_left h₂ hap)
  have hbound := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4*(a*b) by positivity)
  have hbound' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 4)) hQ.le
  have hsq : Q*Q ≤ (4*R)*Q := by
    calc
      Q*Q ≤ (2*a*P)*(2*b*T) := hh
      _ = (4*(a*b))*(P*T) := by ring
      _ ≤ (4*(a*b))*Q := hbound
      _ ≤ (4*R)*Q := hbound'
  by_contra h
  have hpos : 0 < (Q-4*R)*Q := mul_pos (sub_pos.mpr (lt_of_not_ge h)) hQ
  nlinarith only [hsq,hpos]

end W32RadialSupport


namespace W32RadialSupport

-- Algebra behind the exact same-layer factorization; uncompiled research interface.
theorem same_layer_factor (a b x y s : ℤ) :
    (s * (a*x-b*y) + s * (a*x+b*y))^2 +
    (s * (a*y+b*x) + s * (-a*y+b*x))^2 =
      4*(a^2+b^2)*(s*x)^2 := by ring

theorem exceptional_radial_real_parts :
    (17 : ℤ) * (1*4-2*15) = -(13*(1*4+2*15)) := by norm_num

theorem exceptional_radial_norm (Q R : ℤ) :
    4*Q*(17*26*R)^2 = 4*Q*(13*34*R)^2 := by ring

end W32RadialSupport


namespace W32BilateralValuations

theorem low_sum_strict (a b e : ℕ) (h : a+b<e) : a+e>b ∧ b+e>a := by omega

theorem same_orientation_not_low (a b e l : ℕ) (h : e+2*min a b ≤ l) : ¬ l<e := by omega

theorem unresolved_cost (a b e : ℕ) (h : e ≤ a+b) : e-a ≤ b := by omega

theorem opposite_low_recovers (a b e l : ℕ) (h : l=a+b) (hl : l<e) : l-a=b ∧ a+b<e := by omega

end W32BilateralValuations


namespace Fleet661TensorInterpolation

theorem gaussian_sum_norm_transport (a b c d x y : ℤ)
    (h : a^2+b^2=c^2+d^2) :
    (a*x-b*y)^2+(a*y+b*x)^2=(c*x-d*y)^2+(c*y+d*x)^2 := by
  calc
    _ = (a^2+b^2)*(x^2+y^2) := by ring
    _ = (c^2+d^2)*(x^2+y^2) := by rw [h]
    _ = _ := by ring

theorem opposite_tail_norm (a b c d x y : ℤ) :
    ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 =
      (x^2+y^2)*(a^2+b^2+c^2+d^2)+
      2*((a*c+b*d)*(x^2-y^2)-2*(b*c-a*d)*x*y) := by ring

theorem tail_coefficient_injective (s t u v s' t' u' : ℤ)
    (h₁ : s+2*t=s'+2*t') (h₂ : s-2*t=s'-2*t')
    (h₃ : v-4*u=v-4*u') : s=s' ∧ t=t' ∧ u=u' := by
  omega

theorem same_tail_norm_zero {F : Type*} [CommRing F] (a b c d x y : F)
    (hxy : x^2+y^2=0) :
    ((a*x-b*y)+(c*x-d*y))^2+((a*y+b*x)+(c*y+d*x))^2=0 := by
  calc
    _ = (x^2+y^2)*((a+c)^2+(b+d)^2) := by ring
    _ = 0 := by rw [hxy, zero_mul]

theorem opposite_tail_norm_nonzero {F : Type*} [Field F] (a b c d x y : F)
    (h2 : (2:F) ≠ 0) (hxy : x^2+y^2=0) (hx : x ≠ 0)
    (ha : a^2+b^2 ≠ 0) (hb : c^2+d^2 ≠ 0) :
    ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 ≠ 0 := by
  have hy : y^2 = -(x^2) := by linear_combination hxy
  have hp : ((a*c+b*d)*x-(b*c-a*d)*y)*((a*c+b*d)*x+(b*c-a*d)*y) =
      x^2*(a^2+b^2)*(c^2+d^2) := by
    calc
      _ = (a*c+b*d)^2*x^2-(b*c-a*d)^2*y^2 := by ring
      _ = _ := by rw [hy]; ring
  have hf : (a*c+b*d)*x-(b*c-a*d)*y ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) ha) hb) hp.symm
  have he : ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 =
      2*2*x*((a*c+b*d)*x-(b*c-a*d)*y) := by
    calc
      _ = (x^2+y^2)*(a^2+b^2+c^2+d^2)+
        2*((a*c+b*d)*(x^2-y^2)-2*(b*c-a*d)*x*y) := by ring
      _ = _ := by rw [hxy, hy]; ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) hx) hf


theorem opposite_tail_collision_diff_norm_zero {F : Type*} [Field F]
    (a b c d e f x y : F)
    (h2 : (2:F) ≠ 0) (hxy : x^2+y^2=0) (hx : x ≠ 0)
    (ha : a^2+b^2 ≠ 0)
    (heq : ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 =
      ((a*x-b*y)+(e*x+f*y))^2+((a*y+b*x)+(f*x-e*y))^2) :
    (c-e)^2+(d-f)^2=0 := by
  by_contra hn
  apply opposite_tail_norm_nonzero a b (c-e) (d-f) x y h2 hxy hx ha hn
  calc
    _ = (((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2) -
        (((a*x-b*y)+(e*x+f*y))^2+((a*y+b*x)+(f*x-e*y))^2) +
        (x^2+y^2)*(a^2+b^2+2*(e^2+f^2)-2*(c*e+d*f)) := by ring
    _ = 0 := by rw [heq, sub_self, hxy, zero_mul, add_zero]

end Fleet661TensorInterpolation


namespace Fleet661OpposedBox

theorem rotated_box_distance (a b c d : ℤ) :
    (a+d)^2+(b-c)^2 =
      a^2+b^2+c^2+d^2+2*(a*d-b*c) := by ring

theorem odd_odd_norm (a b : ℤ) :
    (2*a+1)^2+(2*b+1)^2 = 2*(2*a^2+2*a+2*b^2+2*b+1) := by ring

theorem multiply_one_add_i_norm (a b : ℤ) :
    (a-b)^2+(a+b)^2 = 2*(a^2+b^2) := by ring

theorem gaussian_division_norm (a b c d x y : ℤ)
    (hx : x=a*c-b*d) (hy : y=a*d+b*c) :
    x^2+y^2=(a^2+b^2)*(c^2+d^2) := by
  rw [hx, hy]
  ring

theorem central_radius_budget (M z e : ℝ)
    (h1 : z ≤ M) (h2 : e ≤ M) :
    z+e ≤ 2*M := by linarith

end Fleet661OpposedBox


namespace Fleet661WeightedIntersection

theorem three_indicator_bound (a b c : Bool) :
    (if a then 1 else 0 : ℕ) + (if b then 1 else 0) + (if c then 1 else 0) ≤
    1 + (if a && b then 1 else 0) + (if a && c then 1 else 0) +
      (if b && c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem triple_exclusion (P B x y z : ℝ)
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxB : x ≤ B) (hyB : y ≤ B) (hzB : z ≤ B)
    (hprod : P ≤ (x*y*z)^2) : P ≤ B^6 := by
  have hxy : x*y ≤ B*B := mul_le_mul hxB hyB hy hB
  have hxyz : x*y*z ≤ B*B*B :=
    mul_le_mul hxy hzB hz (mul_nonneg hB hB)
  have hnn : 0 ≤ x*y*z := mul_nonneg (mul_nonneg hx hy) hz
  have hsq : (x*y*z)*(x*y*z) ≤ (B*B*B)*(B*B*B) :=
    mul_le_mul hxyz hxyz hnn (by positivity)
  nlinarith

theorem weighted_capacity (m W L : ℝ)
    (h : 4*L < W) (hm : m > 0)
    (hc : m*m*W/4 ≤ m*W + m*(m-1)*L) :
    m ≤ (W-L)/(W/4-L) := by
  apply (le_div_iff₀ (by linarith : 0 < W/4-L)).2
  by_contra! hbad
  have hh := mul_pos hm (sub_pos.mpr hbad)
  nlinarith

end Fleet661WeightedIntersection


namespace Fleet661StrongSupport

theorem support_budget (D N S B : ℝ)
    (hD : D ≤ N*S) (hN : 0 ≤ N) (hS : S ≤ B) :
    D ≤ N*B :=
  hD.trans (mul_le_mul_of_nonneg_left hS hN)

theorem attained_far_pair_norm (v P : ℤ) :
    P^2+(2*v-P)^2 = (-P)^2+(2*v-P)^2 := by ring

theorem clean_far_pair_expansion (u v : ℤ) :
    let P := u^2+v^2
    (u-(u-P))^2+(v-(-v+P))^2 =
      (u-(u+P))^2+(v-(-v+P))^2 := by
  dsimp
  ring

end Fleet661StrongSupport


namespace Fleet661FarCircle
theorem determinant_mul (a b x y u v : ℤ) :
    (a*x-b*y)*(b*u+a*v)-(b*x+a*y)*(a*u-b*v) =
      (a^2+b^2)*(x*v-y*u) := by ring

theorem kernel_det {F : Type*} [Field F] (a b x y u v : F)
    (hne : a ≠ 0 ∨ b ≠ 0) (h₁ : a*x+b*y=0) (h₂ : a*u+b*v=0) :
    x*v-y*u=0 := by
  rcases hne with ha | hb
  · have h : a*(x*v-y*u)=0 := by linear_combination v*h₁-y*h₂
    exact (mul_eq_zero.mp h).resolve_left ha
  · have h : b*(x*v-y*u)=0 := by linear_combination x*h₂-u*h₁
    exact (mul_eq_zero.mp h).resolve_left hb

theorem heron_bound (x y z : ℝ) :
    3*(2*x*y+2*y*z+2*z*x-x^2-y^2-z^2) ≤ (x+y+z)^2 := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

theorem centroid_identity (a b c : ℝ) :
    (a-b)^2+(b-c)^2+(c-a)^2 = 3*(a^2+b^2+c^2)-(a+b+c)^2 := by ring

theorem parity_det (a b c d : ℤ) :
    (4:ℤ) ∣ (2*a)*(2*d)-(2*b)*(2*c) := by
  refine ⟨a*d-b*c, ?_⟩
  ring
end Fleet661FarCircle


namespace Fleet661CrossTagCircle

-- Split coordinates at an active prime: the label determines the first coordinate.
theorem split_active_label {F : Type*} [Field F] (a x y : F)
    (hxy : x*y=0) : (-x)*(a-y) = -a*x := by
  linear_combination hxy

theorem split_equal_label_lock {F : Type*} [Field F] (a x y u v : F)
    (ha : a ≠ 0) (hxy : x*y=0) (huv : u*v=0)
    (heq : (-x)*(a-y)=(-u)*(a-v)) : x=u := by
  have h : a*(x-u)=0 := by linear_combination -heq+hxy-huv
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

theorem split_nonzero_label_lock {F : Type*} [Field F] (a x y u v : F)
    (ha : a ≠ 0) (hxy : x*y=0) (huv : u*v=0)
    (heq : (-x)*(a-y)=(-u)*(a-v)) (hn : (-x)*(a-y) ≠ 0) :
    x=u ∧ y=0 ∧ v=0 := by
  have hxu := split_equal_label_lock a x y u v ha hxy huv heq
  have hx : x ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hu : u ≠ 0 := fun hz => hx (hxu.trans hz)
  exact ⟨hxu, (mul_eq_zero.mp hxy).resolve_left hx,
    (mul_eq_zero.mp huv).resolve_left hu⟩

theorem split_zero_label_lock {F : Type*} [Field F] (a x y : F)
    (ha : a ≠ 0) (hxy : x*y=0) (heq : (-x)*(a-y)=0) : x=0 := by
  have h : a*x=0 := by linear_combination -heq+hxy
  exact (mul_eq_zero.mp h).resolve_left ha

-- The actual chord is at most twice the attained radius.
theorem equal_label_chord_bound {X : Type*} [MetricSpace X]
    (a b c : X) (h : dist a b = dist a c) :
    dist b c ≤ 2 * dist a b := by
  calc
    dist b c ≤ dist b a + dist a c := dist_triangle b a c
    _ = 2 * dist a b := by rw [dist_comm b a, ← h]; ring

theorem local_radius_singleton {X : Type*} [MetricSpace X]
    (a b c : X) (P : ℝ) (h : dist a b = dist a c)
    (hsep : b ≠ c → P ≤ (dist b c)^2)
    (hP : 4*(dist a b)^2 < P) : b=c := by
  by_contra hne
  have hc := equal_label_chord_bound a b c h
  have hsq : 0 ≤ (2*dist a b-dist b c)*(2*dist a b+dist b c) :=
    mul_nonneg (sub_nonneg.mpr hc) (by positivity)
  nlinarith [hsep hne, hsq]

-- Dividing the equal-norm secant identity by its nonzero mismatch product.
theorem secant_norm_expansion (D x y u v : ℤ) :
    (u-D*x)^2+(v-D*y)^2-(u^2+v^2) =
      D*(D*(x^2+y^2)-2*(u*x+v*y)) := by ring

theorem secant_norm_cancel (D x y u v : ℤ) (hD : D ≠ 0)
    (heq : (u-D*x)^2+(v-D*y)^2=u^2+v^2) :
    D*(x^2+y^2)=2*(u*x+v*y) := by
  have h : D*(D*(x^2+y^2)-2*(u*x+v*y))=0 := by
    rw [← secant_norm_expansion, heq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD)

theorem cross_tag_det_scale (P D x y u v : ℤ)
    (h : D ∣ x*v-y*u) : P*D*D ∣ P*D*(x*v-y*u) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, by rw [hk]; ring⟩

-- Numerator pair sum in the sparse reciprocal construction.
theorem reciprocal_label_sum (P T z : ℤ) :
    (P+T+2*z)+(P+T-2*z)=2*(P+T) := by ring

end Fleet661CrossTagCircle

namespace Fleet661ActiveReciprocal

theorem private_block_obstruction (P H T S : ℝ)
    (hP : 0 ≤ P) (hT : 0 < T) (hS : 0 ≤ S) (hst : S ≤ T)
    (hlarge : 9 * P * T < H) (hbound : H * T ≤ 9 * P * S^2) :
    False := by
  have hsq : S^2 ≤ T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ T + S by positivity)]
  have hmono : 9 * P * S^2 ≤ 9 * P * T^2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hstrict : (9 * P * T) * T < H * T :=
    mul_lt_mul_of_pos_right hlarge hT
  nlinarith [hbound.trans hmono, hstrict]

theorem pair_overlap_bound (P Q Q' S G : ℝ)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hG : S ≤ G)
    (hQ : Q ≤ 9 * P * S^2) (hQ' : Q' ≤ 9 * P * S^2) :
    max Q Q' ≤ 9 * P * G^2 := by
  have hsq : S^2 ≤ G^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hG) (show 0 ≤ G + S by linarith)]
  have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 9 * P by positivity)
  exact max_le (hQ.trans hm) (hQ'.trans hm)

theorem unordered_moduli_from_sum_product (a b c d : ℝ)
    (hs : a + b = c + d) (hp : a*b = c*d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hz : (a-c)*(a-d)=0 := by nlinarith [congrArg (fun x : ℝ => a*x) hs]
  rcases mul_eq_zero.mp hz with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem conjugate_cross_symmetry (x y u v c s : ℝ) (h : c^2+s^2=1) :
    (x+c*u+s*v)^2+(y+s*u-c*v)^2 =
    x^2+y^2+u^2+v^2+2*(c*(x*u-y*v)+s*(x*v+y*u)) := by
  calc
    _ = x^2+y^2+(c^2+s^2)*(u^2+v^2)+2*(c*(x*u-y*v)+s*(x*v+y*u)) := by ring
    _ = _ := by rw [h]; ring

end Fleet661ActiveReciprocal

namespace Fleet661CommonBisectors

/-- A clean split-prime denominator with zero pairing forces the normal
    to be isotropic; this field lemma is the local algebraic step. -/
theorem normal_isotropic {F : Type*} [Field F]
    (ax ay ux uy : F) (ha : ax ≠ 0)
    (hn : ax ^ 2 + ay ^ 2 = 0)
    (hr : ux * ax - uy * ay = 0) :
    ux ^ 2 + uy ^ 2 = 0 := by
  have h : ax ^ 2 * (ux ^ 2 + uy ^ 2) = 0 := by
    linear_combination (ux * ax + uy * ay) * hr + uy ^ 2 * hn
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha)

/-- Completion of squares for the reciprocal pin circle. -/
theorem line_circle (x y ux uy : ℚ) :
    (2*x-ux)^2 + (2*y+uy)^2 - (ux^2+uy^2) =
      4*(x^2+y^2-(ux*x-uy*y)) := by ring

/-- A secant parallel to the normal with midpoint on the pin line
    gives equal actual squared distances. -/
theorem midpoint_equal_distance (nx ny t px py bx b_y cx cy k : ℝ)
    (hp : nx*px+ny*py=t)
    (hx : cx=bx+k*nx) (hy : cy=b_y+k*ny)
    (hm : nx*(bx+cx)+ny*(b_y+cy)=2*t) :
    (cx-px)^2+(cy-py)^2=(bx-px)^2+(b_y-py)^2 := by
  subst cx
  subst cy
  linear_combination k*hm - 2*k*hp

/-- Factorization underlying the reflected reciprocal pair. -/
theorem reflection_factorization (a b u v : ℚ) :
    (2*a+u)*(2*b+v)-u*v = 2*(2*a*b+a*v+b*u) := by ring

end Fleet661CommonBisectors

namespace Fleet661ReflectionNetwork

/-- Multiplying a normal by a factor of real part one preserves the
    reciprocal pin equation at the conjugate of the remaining product. -/
theorem subset_pin_incidence (x y k : ℤ) :
    (x-k*y)*x - (y+k*x)*(-y) = x^2+y^2 := by ring

/-- The explicit reflected mate c = -v * conjugate b has norm N(v)N(b). -/
theorem explicit_mate_norm (vx vy bx b_y : ℤ) :
    (-(vx*bx+vy*b_y))^2 + (vx*b_y-vy*bx)^2 =
      (vx^2+vy^2)*(bx^2+b_y^2) := by ring

/-- The affine progression of Gaussian factors for gamma = 19+12i. -/
theorem factor_progression (t : ℤ) :
    19*(-5+24*t)-12*(-8+38*t)=1 ∧
    19*(-8+38*t)+12*(-5+24*t)=-212+1010*t := by
  constructor <;> ring

theorem factor_norm_progression (t : ℤ) :
    (-5+24*t)^2+(-8+38*t)^2 = 89-848*t+2020*t^2 := by ring

/-- At a fresh split prime the reduced mixed label is a nonzero
    constant divided by the relative-unit product. -/
theorem reciprocal_fingerprint_lock {F : Type*} [Field F] (c x y : F)
    (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : c/x=c/y) : x=y := by
  have h := (div_eq_div_iff hx hy).mp he
  have hz : c*(y-x)=0 := by linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)).symm

/-- Distinct radial intervals force distinct attained distances. -/
theorem separated_radial_intervals (r s t d e : ℝ)
    (hd : s-r ≤ d) (he : e ≤ t+r)
    (hsep : t+r < s-r) : e < d :=
  lt_of_le_of_lt he (lt_of_lt_of_le hsep hd)

end Fleet661ReflectionNetwork


namespace Fleet661RationalPinEnergy

/-- Cancel the full step multiplier in an actual rational-pin equality. -/
theorem primitive_direction_identity (q tx ty ax ay vx vy k : ℤ)
    (hq : q ≠ 0) (hk : k ≠ 0)
    (h : (q*ax-tx)^2+(q*ay-ty)^2 =
      (q*(ax+k*vx)-tx)^2+(q*(ay+k*vy)-ty)^2) :
    2*(tx*vx+ty*vy)=q*(2*(ax*vx+ay*vy)+k*(vx^2+vy^2)) := by
  have hz : (q*k)*(2*(tx*vx+ty*vy)-
      q*(2*(ax*vx+ay*vy)+k*(vx^2+vy^2))) = 0 := by
    calc
      _ = ((q*ax-tx)^2+(q*ay-ty)^2) -
          ((q*(ax+k*vx)-tx)^2+(q*(ay+k*vy)-ty)^2) := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hq hk))

/-- Two actual dot-product constraints and Bezout give determinant divisibility. -/
theorem congruence_determinant (q tx ty vx vy wx wy a b c r s : ℤ)
    (hbez : a*tx+b*ty+c*q=1)
    (hv : tx*vx+ty*vy=q*r)
    (hw : tx*wx+ty*wy=q*s) : q ∣ vx*wy-vy*wx := by
  refine ⟨a*(wy*r-vy*s)+b*(vx*s-wx*r)+c*(vx*wy-vy*wx), ?_⟩
  calc
    vx*wy-vy*wx = (a*tx+b*ty+c*q)*(vx*wy-vy*wx) := by rw [hbez, one_mul]
    _ = a*(wy*(tx*vx+ty*vy)-vy*(tx*wx+ty*wy))+
        b*(vx*(tx*wx+ty*wy)-wx*(tx*vx+ty*vy))+c*q*(vx*wy-vy*wx) := by ring
    _ = _ := by rw [hv, hw]; ring

/-- In the isotropic case the congruence lattice has norm divisibility. -/
theorem isotropic_direction_norm (q tx ty vx vy a b r s : ℤ)
    (hbez : a*tx^2+b*q=1)
    (ht : tx^2+ty^2=q*r)
    (hv : tx*vx+ty*vy=q*s) : q ∣ vx^2+vy^2 := by
  refine ⟨a*(s*(tx*vx-ty*vy)+r*vy^2)+b*(vx^2+vy^2), ?_⟩
  calc
    vx^2+vy^2 = (a*tx^2+b*q)*(vx^2+vy^2) := by rw [hbez, one_mul]
    _ = a*((tx*vx+ty*vy)*(tx*vx-ty*vy)+(tx^2+ty^2)*vy^2)+
        b*q*(vx^2+vy^2) := by ring
    _ = _ := by rw [ht, hv]; ring

/-- The equality equation permits at most one signed step in a direction. -/
theorem unique_direction_step (ax ay bx b_y vx vy k l : ℝ)
    (hn : vx^2+vy^2 ≠ 0)
    (hk : 2*(bx*vx+b_y*vy)=2*(ax*vx+ay*vy)+k*(vx^2+vy^2))
    (hl : 2*(bx*vx+b_y*vy)=2*(ax*vx+ay*vy)+l*(vx^2+vy^2)) : k=l := by
  have hz : (k-l)*(vx^2+vy^2)=0 := by linear_combination hl-hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

/-- Cramer's rule identities used for the irrational-pin case. -/
theorem two_direction_center (x y vx vy wx wy r s : ℝ)
    (hv : 2*(x*vx+y*vy)=r) (hw : 2*(x*wx+y*wy)=s) :
    2*(vx*wy-vy*wx)*x=wy*r-vy*s ∧
      2*(vx*wy-vy*wx)*y=vx*s-wx*r := by
  constructor
  · linear_combination wy*hv-vy*hw
  · linear_combination vx*hw-wx*hv

/-- The transported mixed label is preserved by an exact unit rotation. -/
theorem transported_label (c s vx vy wx wy : ℚ) (h : c^2+s^2=1) :
    (c*(vx-wx)-s*(vy-wy))^2+(s*(vx-wx)+c*(vy-wy))^2 =
      (vx-wx)^2+(vy-wy)^2 := by
  calc
    _ = (c^2+s^2)*((vx-wx)^2+(vy-wy)^2) := by ring
    _ = _ := by rw [h, one_mul]

end Fleet661RationalPinEnergy

namespace Fleet661CoupledFans

theorem norm_expansion (P Q x y u v s t : ℤ)
    (hx : x^2+y^2=P*s) (hu : u^2+v^2=Q*t) :
    (Q*x-P*u)^2+(Q*y-P*v)^2=P*Q*(Q*s+P*t-2*(x*u+y*v)) := by
  calc
    _ = Q^2*(x^2+y^2)+P^2*(u^2+v^2)-2*P*Q*(x*u+y*v) := by ring
    _ = _ := by rw [hx,hu]; ring

theorem radial_collision (P Q s t t' x y u v u' v' : ℤ)
    (h : Q*s+P*t-2*(x*u+y*v)=Q*s+P*t'-2*(x*u'+y*v')) :
    P*(t-t')=2*(x*(u-u')+y*(v-v')) := by linarith

theorem content_divides (P t t' g x y u v : ℤ)
    (h : P*(t-t')=2*((g*x)*u+(g*y)*v)) :
    2*g ∣ P*(t-t') := by
  refine ⟨x*u+y*v, ?_⟩
  rw [h]
  ring

theorem dot_square_bound (x y u v : ℝ) :
    (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  nlinarith [sq_nonneg (x*v-y*u)]

end Fleet661CoupledFans

namespace Fleet661MaximumContent

/-- The weighted-cut quadratic is increasing on the relevant interval. -/
theorem weighted_cut_upper (m S L W : ℝ)
    (hm : 0 ≤ m) (hLW : L ≤ W) (hS : S ≤ m*L/2) :
    m*S*W-S^2 ≤ m^2*(L*W/2-L^2/4) := by
  have h1 : 0 ≤ m*L/2-S := sub_nonneg.mpr hS
  have h2 : 0 ≤ m*W-(m*L/2+S) := by
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hLW)]
  nlinarith [mul_nonneg h1 h2]

/-- Collect the logarithmic secant and weighted-cut bounds. -/
theorem collect_log_budget (m L W c e : ℝ)
    (h : (m-1)*(L-2*c)-2*e ≤ m*L-m*L^2/(2*W)) :
    m*L^2/(2*W) ≤ L+2*(m-1)*c+2*e := by
  nlinarith only [h]

/-- Shared content of two endpoints divides the radial-index difference
after multiplication by the other modulus. -/
theorem common_content_congruence (Q P s s' t t' d a b : ℤ)
    (hP : d ∣ P) (ha : d ∣ a) (hb : d ∣ b)
    (he : Q*s+P*t-2*a=Q*s'+P*t'-2*b) : d ∣ Q*(s-s') := by
  obtain ⟨u, hu⟩ := hP
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  refine ⟨u*(t'-t)+2*(v-w), ?_⟩
  rw [hu,hv,hw] at he
  linear_combination he

/-- The numerical constant in the uniform four-fiber obstruction. -/
theorem five_exclusion (l : ℝ) (hl : (31:ℝ)/64 ≤ l)
    (h : l^2/2-l/5 ≤ (1:ℝ)/128) : False := by
  nlinarith [sq_nonneg (l-(31:ℝ)/64)]

end Fleet661MaximumContent

namespace Fleet661OverlapLattices

theorem norm_product (a b c d : ℤ) :
    (a*c-b*d)^2 + (a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by
  ring

theorem equal_label_radial (D s t t' c c' : ℤ)
    (h : D*(s+t)-c = D*(s+t')-c') :
    D*(t-t') = c-c' := by
  linear_combination h

theorem equal_distance_even (a b x y z w : ℤ)
    (h : (x-a)^2 + (y-b)^2 = (z-a)^2 + (w-b)^2) :
    (2 : ℤ) ∣ (x-z)^2+(y-w)^2 := by
  refine ⟨(x-z)*(x-a)+(y-w)*(y-b), ?_⟩
  linear_combination -h

theorem secant_radius (r2 x y z w : ℝ)
    (h1 : x^2+y^2 ≤ r2) (h2 : z^2+w^2 ≤ r2) :
    (x-z)^2+(y-w)^2 ≤ 4*r2 := by
  nlinarith [sq_nonneg (x+z), sq_nonneg (y+w)]

theorem parity_sharp_exclusion (D r2 N k : ℝ)
    (hk : 1 ≤ k) (hd : 0 < D) (hN : N = 2*D*k)
    (hR : N ≤ 4*r2) (hlarge : 2*r2 < D) : False := by
  nlinarith [mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hk)]

end Fleet661OverlapLattices

namespace Fleet661.DependentCharacters

/-- A rank-two minor of a difference of two rank-one outer products. -/
theorem outer_sub_minor {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) :
    (x₁*y₁-u₁*v₁)*(x₂*y₂-u₂*v₂) -
      (x₁*y₂-u₁*v₂)*(x₂*y₁-u₂*v₁) =
      -((x₁*u₂-x₂*u₁)*(y₁*v₂-y₂*v₁)) := by
  ring

/-- Independent pairs on both sides give a nonzero minor. -/
theorem outer_sub_minor_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R)
    (hx : x₁*u₂-x₂*u₁ ≠ 0) (hy : y₁*v₂-y₂*v₁ ≠ 0) :
    (x₁*y₁-u₁*v₁)*(x₂*y₂-u₂*v₂) -
      (x₁*y₂-u₁*v₂)*(x₂*y₁-u₂*v₁) ≠ 0 := by
  rw [outer_sub_minor]
  exact neg_ne_zero.mpr (mul_ne_zero hx hy)

/-- At an extreme signed coefficient, the midpoint equation locks both words. -/
theorem signed_extreme_midpoint (a b c : ℤ)
    (ha : a = 1 ∨ a = -1)
    (hb₁ : -1 ≤ b) (hb₂ : b ≤ 1)
    (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1)
    (h : b+c = 2*a) : b = a ∧ c = a := by
  rcases ha with ha | ha <;> omega

/-- The nonconstant local ratio at (1-X) versus X. -/
theorem local_ratio_not_constant (c : ℚ) :
    ¬ (∀ t : ℚ, 5-2*t = c*(2-t)) := by
  intro h
  have h0 := h 0
  have h1 := h 1
  norm_num at h0 h1
  linarith

end Fleet661.DependentCharacters

namespace Fleet661LabelSensitive

/-- Elementary equal-product difference identity used in the Gaussian valuation step. -/
theorem equal_product_difference {R : Type*} [CommRing R]
    (a b c d : R) (h : a*b=c*d) : a*(b-d)=(c-a)*d := by
  linear_combination h

theorem square_sub_even (x : ℤ) : (2 : ℤ) ∣ x^2-x := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x=2*k ∨ x=2*k+1 := ⟨x/2, by omega⟩
  rcases hk with hk | hk
  · refine ⟨2*k^2-k, ?_⟩
    rw [hk]
    ring
  · refine ⟨2*k^2+k, ?_⟩
    rw [hk]
    ring

/-- For an odd rational denominator, the actual circle secant equation implies
both the trace congruence and the parity congruence, without assuming either. -/
theorem normalized_secant (q a b X Y x y k : ℤ)
    (hq : q=2*k+1)
    (h : q*(x^2+y^2+2*(X*x+Y*y))=2*(a*x+b*y)) :
    (q ∣ a*x+b*y) ∧ (2 ∣ x+y) := by
  let N := x^2+y^2+2*(X*x+Y*y)
  let w := a*x+b*y-k*N
  have hN : N=2*w := by
    dsimp [w,N]
    linear_combination h-(x^2+y^2+2*(X*x+Y*y))*hq
  constructor
  · refine ⟨w, ?_⟩
    have hh : 2*(a*x+b*y)=2*(q*w) := by
      calc
        2*(a*x+b*y) = q*N := h.symm
        _ = 2*(q*w) := by rw [hN]; ring
    omega
  · obtain ⟨e,he⟩ := square_sub_even x
    obtain ⟨f,hf⟩ := square_sub_even y
    refine ⟨w-e-f-X*x-Y*y, ?_⟩
    dsimp [N] at hN
    linear_combination hN-he-hf

/-- Two trace congruences give determinant divisibility using an explicit
Bezout certificate for the primitive center numerator and denominator. -/
theorem trace_det_dvd (q a b x y u v α β γ r s : ℤ)
    (hb : a*α+b*β+q*γ=1)
    (h1 : a*x+b*y=q*r) (h2 : a*u+b*v=q*s) :
    q ∣ x*v-y*u := by
  refine ⟨α*(r*v-s*y)+β*(x*s-u*r)+γ*(x*v-y*u), ?_⟩
  linear_combination (α*v-β*u)*h1+(β*x-α*y)*h2-(x*v-y*u)*hb

/-- The parity-sharp doubled triangle area for a central rational circle. -/
theorem central_circle_triangle (q a b X Y x y u v k α β γ : ℤ)
    (hq : q=2*k+1) (hb : a*α+b*β+q*γ=1)
    (h1 : q*(x^2+y^2+2*(X*x+Y*y))=2*(a*x+b*y))
    (h2 : q*(u^2+v^2+2*(X*u+Y*v))=2*(a*u+b*v)) :
    2*q ∣ x*v-y*u := by
  obtain ⟨⟨r,hr⟩,⟨c,hc⟩⟩ := normalized_secant q a b X Y x y k hq h1
  obtain ⟨⟨s,hs⟩,⟨d,hd⟩⟩ := normalized_secant q a b X Y u v k hq h2
  obtain ⟨t,ht⟩ := trace_det_dvd q a b x y u v α β γ r s hb hr hs
  have he : x*v-y*u=2*(x*d-c*u) := by
    linear_combination x*hd-u*hc
  have hw : t=2*(x*d-c*u-k*t) := by
    linear_combination he-ht-t*hq
  refine ⟨x*d-c*u-k*t, ?_⟩
  calc
    x*v-y*u = q*t := ht
    _ = q*(2*(x*d-c*u-k*t)) := congrArg (fun z => q*z) hw
    _ = (2*q)*(x*d-c*u-k*t) := by ring

theorem gaussian_det_scale (j l x y u v : ℤ) :
    (j*x-l*y)*(l*u+j*v)-(l*x+j*y)*(j*u-l*v) =
      (j^2+l^2)*(x*v-y*u) := by
  ring

/-- Scaling the actual normalized circle by an integer Gaussian factor J
multiplies its parity-sharp determinant divisor by N(J). -/
theorem scaled_circle_triangle (q a b X Y x y u v k α β γ j l : ℤ)
    (hq : q=2*k+1) (hb : a*α+b*β+q*γ=1)
    (h1 : q*(x^2+y^2+2*(X*x+Y*y))=2*(a*x+b*y))
    (h2 : q*(u^2+v^2+2*(X*u+Y*v))=2*(a*u+b*v)) :
    2*q*(j^2+l^2) ∣ (j*x-l*y)*(l*u+j*v)-(l*x+j*y)*(j*u-l*v) := by
  obtain ⟨t,ht⟩ := central_circle_triangle q a b X Y x y u v k α β γ hq hb h1 h2
  refine ⟨t, ?_⟩
  rw [gaussian_det_scale,ht]
  ring

end Fleet661LabelSensitive

namespace Fleet661DualDirections

open scoped BigOperators

/-- Two distinct pins witnessing the same target pair have perpendicular secants. -/
theorem shared_bisector_perp (ax ay bx bY cx cy dx dy : ℝ)
    (h1 : (ax-cx)^2+(ay-cy)^2=(ax-dx)^2+(ay-dy)^2)
    (h2 : (bx-cx)^2+(bY-cy)^2=(bx-dx)^2+(bY-dy)^2) :
    (ax-bx)*(dx-cx)+(ay-bY)*(dy-cy)=0 := by
  nlinarith [h1,h2]

/-- Exact offset of an integral bisector with a nonzero common secant factor. -/
theorem bisector_scaled_dot (ax ay bx bY dx dy g : ℤ)
    (hg : g ≠ 0)
    (h : (ax-bx)^2+(ay-bY)^2=(ax-bx-g*dx)^2+(ay-bY-g*dy)^2) :
    2*(ax*dx+ay*dy)=2*(bx*dx+bY*dy)+g*(dx^2+dy^2) := by
  have he : g*(2*(ax*dx+ay*dy)-(2*(bx*dx+bY*dy)+g*(dx^2+dy^2)))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hg)

/-- Finite Cauchy, proved by adding one row and summing its square differences. -/
theorem finite_cauchy {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ)*(∑ i ∈ s, (f i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc : 2*f a*(∑ i ∈ s, f i) ≤ (s.card : ℝ)*(f a)^2 + ∑ i ∈ s, (f i)^2 := by
      calc
        _ = ∑ i ∈ s, (2*f a)*f i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ s, ((f a)^2+(f i)^2) := by
          exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (f a-f i)]
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    nlinarith [ih,hc]

/-- The actual pair-incidence second moment, for multiplicity weights. -/
theorem finite_pair_energy {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ)*
      ((∑ i ∈ s, f i)+2*(∑ i ∈ s, ((f i)^2-f i)/2)) := by
  have h : (∑ i ∈ s, f i)+2*(∑ i ∈ s, ((f i)^2-f i)/2) =
      ∑ i ∈ s, (f i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact finite_cauchy s f

/-- Sum pinned Cauchy over all rows of a finite palette multiplicity table. -/
theorem finite_row_energy {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (N : ℝ) (hrows : ∀ a ∈ s, ∑ j ∈ t, f a j = N) :
    (s.card : ℝ)*N^2 ≤ (t.card : ℝ)*(∑ a ∈ s, ∑ j ∈ t, (f a j)^2) := by
  have h : ∀ a ∈ s, N^2 ≤ (t.card : ℝ)*(∑ j ∈ t, (f a j)^2) := by
    intro a ha
    rw [← hrows a ha]
    exact finite_cauchy t (f a)
  calc
    _ = ∑ a ∈ s, N^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ s, (t.card : ℝ)*(∑ j ∈ t, (f a j)^2) := Finset.sum_le_sum h
    _ = _ := by rw [Finset.mul_sum]

theorem second_moment_discriminant (E Q S : ℝ)
    (h : E^2 ≤ Q*(E+2*S)) :
    (2*E-Q)^2 ≤ Q^2+8*Q*S := by
  nlinarith [h]

/-- Combine the two incidence moments without a division or a positive-size premise. -/
theorem dual_energy_combined (M N K E Q S : ℝ)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (h1 : M*N^2 ≤ K*(M*N+2*E))
    (h2 : E^2 ≤ Q*(E+2*S)) :
    M*N^2 ≤ K*(M*N+Q+Real.sqrt (Q^2+8*Q*S)) := by
  have hd : 0 ≤ Q^2+8*Q*S := by positivity
  have hs := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (Q^2+8*Q*S)
  have he : 2*E ≤ Q+Real.sqrt (Q^2+8*Q*S) := by
    by_contra! ht
    have hp : 0 < (2*E-Q-Real.sqrt (Q^2+8*Q*S))*
        (2*E-Q+Real.sqrt (Q^2+8*Q*S)) := mul_pos (by linarith) (by linarith)
    nlinarith [second_moment_discriminant E Q S h2]
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hK)

end Fleet661DualDirections

namespace Fleet661

theorem twoBand_sum_product_swap {F : Type*} [Field F] (x y u v : F)
    (hs : x + y = u + v) (hp : x * y = u * v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hz : (x - u) * (x - v) = 0 := by
    calc
      (x - u) * (x - v) = x * x - x * (u + v) + u * v := by ring
      _ = x * x - x * (x + y) + x * y := by rw [← hs, ← hp]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hz with h | h
  · have he : x = u := sub_eq_zero.mp h
    left
    exact ⟨he, by rw [he] at hs; exact add_left_cancel hs⟩
  · have he : x = v := sub_eq_zero.mp h
    right
    exact ⟨he, by rw [he, add_comm u v] at hs; exact add_left_cancel hs⟩

theorem twoBand_slope_quadratic_expand {F : Type*} [Field F]
    (X Y C N l m : F) :
    Y - m * C + m^2 * X - (l - m)^2 * N =
      (X - N) * m^2 + (2 * l * N - C) * m + (Y - l^2 * N) := by
  ring

theorem twoBand_degenerate_slope_norm {F : Type*} [Field F]
    (X Y C N l : F) (hx : X = N) (hy : Y = l^2 * N)
    (hc : C = 2 * l * N) : Y - l * C + l^2 * X = 0 := by
  rw [hx, hy, hc]
  ring

theorem twoBand_fixed_pin_recovery {F : Type*} [Field F]
    (l m p u v t x : F) (hd : l ≠ m) (hp : p ≠ 0)
    (h1 : (l - m) * p * u = t - m * x)
    (h2 : (l - m) * p * v = t - m * x) : u = v := by
  have hz : (l - m) * p * (u - v) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact False.elim ((mul_ne_zero (sub_ne_zero.mpr hd) hp) h)
  · exact sub_eq_zero.mp h

theorem twoBand_quadratic_three_roots {F : Type*} [Field F]
    (a b c r s t : F) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : a*r^2+b*r+c=0) (hs : a*s^2+b*s+c=0)
    (ht : a*t^2+b*t+c=0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : (r-s)*(a*(r+s)+b)=0 := by linear_combination hr-hs
  have h2 : (r-t)*(a*(r+t)+b)=0 := by linear_combination hr-ht
  have e1 : a*(r+s)+b=0 :=
    (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrs)
  have e2 : a*(r+t)+b=0 :=
    (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hrt)
  have h3 : a*(s-t)=0 := by linear_combination e1-e2
  have ha : a=0 := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hst)
  have hb : b=0 := by simpa [ha] using e1
  have hc : c=0 := by simpa [ha,hb] using hr
  exact ⟨ha,hb,hc⟩

end Fleet661

namespace Fleet661

theorem twoBand_complex_slope_expand {F : Type*} [CommRing F]
    (X Y N T Tc l lc m mc : F) :
    Y - m * Tc - mc * T + m * mc * X - (l - m) * (lc - mc) * N =
      (X - N) * m * mc + (lc * N - Tc) * m + (l * N - T) * mc +
        Y - l * lc * N := by
  ring

theorem twoBand_positive_difference_product (a b c d : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hsub : a - b = c - d)
    (hmul : a * b = c * d) : a = c ∧ b = d := by
  have hz : (a - c) * (a + d) = 0 := by
    linear_combination hmul + a * hsub
  have hpos : 0 < a + d := add_pos ha hd
  have he : a = c := sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_right (ne_of_gt hpos))
  exact ⟨he, by linarith⟩

theorem twoBand_extraction_threshold (n k : ℝ) (h : 20*k < n) :
    4*k < (n-12*k)/2 := by linarith

theorem twoBand_extraction_mass (n k b : ℝ) (h : (n-4*k)/2 ≤ b) :
    (n-12*k)/2 ≤ b-4*k := by linarith

end Fleet661

namespace Fleet661

/-- Scalar energy expansion behind the maximal-energy shift restriction. -/
theorem sparseMahler_energy_scalar (a h : ℝ) :
    (a - h)^2 - a^2 = h^2 - 2*a*h := by ring

theorem sparseMahler_energy_restrict (A B H C : ℝ)
    (h₁ : B = A + H - 2*C)
    (h₂ : B ≤ A) : H ≤ 2*C := by
  linarith

/-- Each allowed shift consumes at least half the difference energy. -/
theorem sparseMahler_shift_count {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (e B : ℝ)
    (h : ∀ i ∈ S, e ≤ 2 * |c i|)
    (hB : (∑ i ∈ S, |c i|) ≤ B) :
    (S.card : ℝ) * e ≤ 2 * B := by
  calc
    (S.card : ℝ) * e = ∑ _i ∈ S, e := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, 2 * |c i| := Finset.sum_le_sum h
    _ = 2 * ∑ i ∈ S, |c i| := by rw [Finset.mul_sum]
    _ ≤ 2 * B := by linarith

theorem sparseMahler_quadratic_angle (a b : ℝ) :
    (a^2+b^2)^2 - (a^2-b^2)^2 = 4*a^2*b^2 := by ring

theorem sparseMahler_energy_budget (A B E : ℝ)
    (hA : A ≤ E) (hB : B ≤ E) : 2*A + 2*B ≤ 4*E := by linarith

end Fleet661

namespace Fleet661

/-- Scalar endpoint of the Blaschke/Wiener coefficient argument. -/
theorem gaussianMahler_gap_scalar (r : ℝ) (hr : 0 ≤ r)
    (h : r ≤ 2 * (1-r^2)) :
    r ≤ (Real.sqrt 17 - 1)/4 := by
  have hs : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (17 : ℝ)
  by_contra! hc
  have h₁ : 0 < 4*r+1-Real.sqrt 17 := by linarith
  have h₂ : 0 < 4*r+1+Real.sqrt 17 := by linarith
  nlinarith [mul_pos h₁ h₂]

theorem gaussianMahler_gap_norm (a b c d : ℤ) :
    (a*c-b*d)^2 + (a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring

theorem gaussianMahler_seed_equal :
    (-6270 : ℤ)^2+2932^2 = (-6750 : ℤ)^2+1532^2 := by norm_num

theorem gaussianMahler_seed_normalized :
    (70 : ℤ)*(-93)-(-24)*10 = -6270 ∧
    70*10+(-24)*(-93) = 2932 ∧
    70*(-93)-(-24)*(-10) = -6750 ∧
    70*(-10)+(-24)*(-93) = 1532 := by norm_num

theorem gaussianMahler_two_sign_norm_sum (a b c d : ℤ) :
    ((a+c)^2+(b+d)^2)+((a-c)^2+(b-d)^2) =
      2*(a^2+b^2)+2*(c^2+d^2) := by ring

theorem gaussianMahler_gap_budget (X Y P : ℝ)
    (h₁ : P ≤ X) (h₂ : X ≤ Y) (h₃ : Y < P) : False := by linarith

end Fleet661

namespace Fleet661

/-- Cancellation of one invertible radix modulo a block ideal. -/
theorem exceptionalLag_cancel {R : Type*} [CommRing R]
    (a b m u v : R) (hbez : a*u + m*v = 1)
    (h : m ∣ a*b) : m ∣ b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨u*c+v*b, ?_⟩
  calc
    b = (a*u+m*v)*b := by rw [hbez, one_mul]
    _ = u*(a*b)+m*(v*b) := by ring
    _ = m*(u*c+v*b) := by rw [hc]; ring

theorem exceptionalLag_compare {R : Type*} [CommRing R]
    (a m u v x y z w : R) (hbez : a*u+m*v=1)
    (h : a*x+m*z=a*y+m*w) : m ∣ x-y := by
  apply exceptionalLag_cancel a (x-y) m u v hbez
  refine ⟨w-z, ?_⟩
  linear_combination h

def exceptionalLag_priorDigits : Finset (ℤ × ℤ) :=
  {(0,0), (93,-10), (93,10), (-93,10), (0,20), (-93,-10), (0,-20)}

def exceptionalLag_triangleDigits : Finset (ℤ × ℤ) :=
  {(0,0), (1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}

theorem exceptionalLag_priorFive :
    ((exceptionalLag_priorDigits.product exceptionalLag_priorDigits).image
      (fun t => ((-5)*(t.1.1+7*t.1.2)+9*(t.2.1+7*t.2.2)) % 25)).card = 13 := by
  decide

theorem exceptionalLag_priorThirteen :
    ((exceptionalLag_priorDigits.product exceptionalLag_priorDigits).image
      (fun t => ((-195)*(t.1.1+99*t.1.2)+201*(t.2.1+99*t.2.2)) % 169)).card = 21 := by
  decide

theorem exceptionalLag_triangleFive :
    (exceptionalLag_triangleDigits.image (fun t => (t.1+2*t.2)%5)).card = 5 := by
  decide

theorem exceptionalLag_triangleThirteen :
    (exceptionalLag_triangleDigits.image (fun t => (t.1+8*t.2)%13)).card = 7 := by
  decide

theorem exceptionalLag_triangleSeventeen :
    (exceptionalLag_triangleDigits.image (fun t => (t.1+4*t.2)%17)).card = 7 := by
  decide

theorem exceptionalLag_localWitness :
    ((9:ℤ)-6)^2+(3-5)^2 = 13 ∧
    ((9:ℤ)-11)^2+(3-0)^2 = 13 ∧
    ((4:ℤ)-6)^2+(8-5)^2 = 13 := by norm_num

theorem exceptionalLag_energyMismatch :
    ((-1:ℤ)^2+1^2)+(1^2+(-1)^2)+((-1)^2+0^2) = 5 ∧
    ((-1:ℤ)^2+1^2)+(0^2+0^2)+((-1)^2+0^2) = 3 := by norm_num

end Fleet661

namespace Fleet661

theorem exceptionalLag_max_energy {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ M)
    (hs : (∑ i ∈ S, f i) ≤ 1) :
    (∑ i ∈ S, (f i)^2) ≤ M := by
  calc
    (∑ i ∈ S, (f i)^2) ≤ ∑ i ∈ S, M * f i :=
      Finset.sum_le_sum fun i hi => by
        have ht := mul_le_mul_of_nonneg_right (hf i hi).2 (hf i hi).1
        nlinarith
    _ = M * ∑ i ∈ S, f i := by rw [Finset.mul_sum]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hs hM
    _ = M := mul_one M

theorem exceptionalLag_max_gap (E M S m d : ℝ)
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hmin : m ≤ M)
    (hE : E ≤ M*S) (hS : S ≤ 1-d) :
    m*d ≤ M-E := by
  have h1 := mul_le_mul_of_nonneg_left hS hM
  have h2 := mul_le_mul_of_nonneg_right hmin hd
  nlinarith

theorem exceptionalLag_shift_gap_scalar (q v l E : ℝ)
    (hq : 0 < q) (hE : 0 ≤ E) (hl : l ≤ q)
    (hv : 1 ≤ q*v^2) (hpath : v^2 ≤ l*E) :
    1 ≤ q^2*E := by
  have h1 := mul_le_mul_of_nonneg_right hl hE
  have h2 := mul_le_mul_of_nonneg_left (hpath.trans h1) hq.le
  nlinarith

end Fleet661

namespace Fleet661

def blockCutShift (u t : ℤ × ℤ) : ℤ × ℤ :=
  (u.1+t.1,u.2+t.2)

def blockCutDist (u v : ℤ × ℤ) : ℤ :=
  (u.1-v.1)^2+(u.2-v.2)^2

def blockCutPoint (u t : ℤ × ℤ) (s : Bool) : ℤ × ℤ :=
  if s then blockCutShift u t else u

def blockCutLabels (u v t : ℤ × ℤ) (s r : Bool) : Finset ℤ :=
  if s = r then {blockCutDist (blockCutShift u t) v,
    blockCutDist u (blockCutShift v t)}
  else {blockCutDist u v}

theorem blockCut_dist_comm (u v : ℤ × ℤ) :
    blockCutDist u v = blockCutDist v u := by
  simp only [blockCutDist]
  ring

theorem blockCut_dist_shift (u v t : ℤ × ℤ) :
    blockCutDist (blockCutShift u t) (blockCutShift v t) =
      blockCutDist u v := by
  simp only [blockCutDist, blockCutShift]
  ring

/-- Both ordered mixed edges between a pair of translated base vertices. -/
theorem blockCut_edge_labels (u v t : ℤ × ℤ) (s r : Bool) :
    ({blockCutDist (blockCutPoint u t s) (blockCutPoint v t (!r)),
      blockCutDist (blockCutPoint v t r) (blockCutPoint u t (!s))} : Finset ℤ)
      = blockCutLabels u v t s r := by
  cases s <;> cases r
  all_goals ext x
  all_goals simp [blockCutPoint, blockCutLabels, blockCut_dist_shift, blockCut_dist_comm]
  all_goals tauto

/-- To exclude one label the parity constraints are exact, not heuristic. -/
theorem blockCut_forbidden_iff (u v t : ℤ × ℤ) (s r : Bool) (L : ℤ) :
    L ∉ blockCutLabels u v t s r ↔
      (L = blockCutDist u v → s = r) ∧
      ((L = blockCutDist (blockCutShift u t) v ∨
        L = blockCutDist u (blockCutShift v t)) → s ≠ r) := by
  by_cases hs : s = r <;> simp [blockCutLabels, hs]

theorem blockCut_unavoidable (u v t : ℤ × ℤ) (s r : Bool) (L : ℤ)
    (h : L = blockCutDist u v)
    (h' : L = blockCutDist (blockCutShift u t) v ∨
      L = blockCutDist u (blockCutShift v t)) :
    L ∈ blockCutLabels u v t s r := by
  by_contra hn
  obtain ⟨he, hne⟩ := (blockCut_forbidden_iff u v t s r L).mp hn
  exact (hne h') (he h)

/-- Extend any finite coordinate map by one coordinate with bounded conditional branching. -/
theorem blockLag_append_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ) (M : ℕ)
    (hf : ∀ y ∈ S.image f,
      ((S.filter (fun x => f x = y)).image g).card ≤ M) :
    (S.image (fun x => (f x,g x))).card ≤ M * (S.image f).card := by
  classical
  let T := S.image (fun x => (f x,g x))
  have hProj : T.image Prod.fst = S.image f := by
    simp [T, Finset.image_image, Function.comp_def]
  change T.card ≤ M * (S.image f).card
  rw [← hProj]
  refine Finset.card_le_mul_card_image T M ?_
  intro y hy
  have hy' : y ∈ S.image f := hProj ▸ hy
  have hsub : T.filter (fun p => p.1 = y) ⊆
      ((S.filter (fun x => f x = y)).image g).image (fun z => (y,z)) := by
    intro p hp
    obtain ⟨hpT,hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hpT
    have hfx : f x = y := by
      rw [← hxp] at hpf
      exact hpf
    refine Finset.mem_image.mpr ⟨g x,
      Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hfx⟩,rfl⟩,?_⟩
    rw [← hfx,hxp]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (hf y hy'))

theorem blockLag_compose_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (a b : ℕ)
    (hf : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card ≤ a)
    (hg : ∀ z ∈ (S.image f).image g,
      ((S.image f).filter (fun y => g y = z)).card ≤ b) :
    S.card ≤ (a*b) * ((S.image f).image g).card := by
  have h₁ : S.card ≤ a * (S.image f).card :=
    Finset.card_le_mul_card_image S a hf
  have h₂ : (S.image f).card ≤ b * ((S.image f).image g).card :=
    Finset.card_le_mul_card_image (S.image f) b hg
  exact h₁.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left a h₂)

def blockCutRedundantDigits : Finset (ℤ × ℤ) :=
  {(0,0),(1,0),(0,1),(2,-1),(2,1)}

theorem blockCut_redundant_first_quotient :
    (blockCutRedundantDigits.image (fun t => (t.1+2*t.2)%5)).card = 4 ∧
    (blockCutRedundantDigits.image (fun t => (t.1-2*t.2)%5)).card = 4 := by
  decide

theorem blockCut_redundant_padded_quotient :
    (blockCutRedundantDigits.image (fun t => (t.1+7*t.2)%25)).card = 5 := by
  decide

end Fleet661


namespace Fleet661Diffuse

theorem transverse_small_wing (x y t : ℝ)
    (ht : t ≤ 1 / 16) (hxy : 2 * x * y ≤ t) :
    x ≤ 3 / 16 ∨ y ≤ 3 / 16 := by
  by_contra! h
  rcases h with ⟨hx, hy⟩
  have h₁ : (3 / 16 : ℝ) * (3 / 16) < x * (3 / 16) :=
    mul_lt_mul_of_pos_right hx (by norm_num)
  have h₂ : x * (3 / 16) < x * y :=
    mul_lt_mul_of_pos_left hy (by linarith)
  linarith

theorem outside_mass_bound (e a b : ℝ)
    (hb : 0 ≤ b) (ha : 1 / 2 ≤ a) (h : a * b ≤ e) :
    b ≤ 2 * e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb]

theorem joint_defect_bound (e a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 2 * e)
    (hb' : b ≤ 2 * e) (he : e ≤ 1 / 64)
    (h : a * (3 / 4 - b) + b * (3 / 4 - a) ≤ e) :
    (23 / 32 : ℝ) * (a + b) ≤ e := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hb')
  have h₂ := mul_nonneg hb (sub_nonneg.mpr ha')
  have h₃ := mul_nonneg (add_nonneg ha hb) (sub_nonneg.mpr he)
  nlinarith

theorem secant_linearization (a b c e x y u v : ℤ)
    (h : (c - (a*x-b*y))^2 + (e - (a*y+b*x))^2 =
         (c - (a*u-b*v))^2 + (e - (a*v+b*u))^2) :
    (a^2+b^2) * ((x^2+y^2)-(u^2+v^2)) =
      2*((a*c+b*e)*(x-u)+(a*e-b*c)*(y-v)) := by
  linear_combination h

theorem secant_modulus (a b c e x y u v : ℤ)
    (h : (c - (a*x-b*y))^2 + (e - (a*y+b*x))^2 =
         (c - (a*u-b*v))^2 + (e - (a*v+b*u))^2) :
    (a^2+b^2) ∣ 2*((a*c+b*e)*(x-u)+(a*e-b*c)*(y-v)) := by
  exact ⟨(x^2+y^2)-(u^2+v^2), (secant_linearization a b c e x y u v h).symm⟩

end Fleet661Diffuse


namespace Fleet661.RectangleSecant

theorem dot_dvd_of_circle
    (q x y u v r s : ℤ)
    (h : 2 * (x*u+y*v) = q*(u^2+v^2))
    (hb : 2*r+q*s = 1) :
    q ∣ x*u+y*v := by
  refine ⟨r*(u^2+v^2)+s*(x*u+y*v), ?_⟩
  linear_combination r*h - (x*u+y*v)*hb

theorem multiplied_norm_dvd
    (q x y u v : ℤ)
    (hn : q ∣ x^2+y^2)
    (hd : q ∣ x*u+y*v) :
    q ∣ x^2*(u^2+v^2) := by
  obtain ⟨c,hc⟩ := hn
  obtain ⟨d,hd⟩ := hd
  refine ⟨d*(x*u-y*v)+c*v^2, ?_⟩
  linear_combination (x*u-y*v)*hd + v^2*hc

theorem norm_dvd_cancel
    (q x u v r s : ℤ)
    (h : q ∣ x^2*(u^2+v^2))
    (hb : x^2*r+q*s = 1) :
    q ∣ u^2+v^2 := by
  obtain ⟨c,hc⟩ := h
  refine ⟨r*c+s*(u^2+v^2), ?_⟩
  linear_combination r*hc - (u^2+v^2)*hb

theorem cubic_secant
    (q x y u v r s t w : ℤ)
    (hc : 2*(x*u+y*v) = q*(u^2+v^2))
    (hn : q ∣ x^2+y^2)
    (hb : 2*r+q*s = 1)
    (hx : x^2*t+q*w = 1) :
    q^3 ∣ (q*u)^2+(q*v)^2 := by
  have hdot := dot_dvd_of_circle q x y u v r s hc hb
  have hmul := multiplied_norm_dvd q x y u v hn hdot
  obtain ⟨c,h⟩ := norm_dvd_cancel q x u v t w hmul hx
  refine ⟨c, ?_⟩
  linear_combination q^2*h

theorem two_class_cut (a b : ℤ) :
    4*a*b ≤ (a+b)^2 := by
  nlinarith [sq_nonneg (a-b)]

end Fleet661.RectangleSecant


namespace Fleet661.RookAlternatives

theorem common_row_cross {X Y : Type*} (x u : X) (y z v : Y) (hne : y ≠ z) :
    ((u = x ∨ v = y) ∧ (u = x ∨ v = z)) ↔ u = x := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h₁ | h₁
    · exact h₁
    · rcases h₂ with h₂ | h₂
      · exact h₂
      · exact False.elim (hne (h₁.symm.trans h₂))
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

theorem opposite_corner_cross {X Y : Type*} (x u a : X) (y v b : Y)
    (hx : x ≠ u) (hy : y ≠ v) :
    ((a = x ∨ b = y) ∧ (a = u ∨ b = v)) ↔
      ((a = x ∧ b = v) ∨ (a = u ∧ b = y)) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact False.elim (hx (h₁.symm.trans h₂))
      · exact Or.inl ⟨h₁,h₂⟩
    · rcases h₂ with h₂ | h₂
      · exact Or.inr ⟨h₂,h₁⟩
      · exact False.elim (hy (h₁.symm.trans h₂))
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact ⟨Or.inl h₁, Or.inr h₂⟩
    · exact ⟨Or.inr h₂, Or.inl h₁⟩

end Fleet661.RookAlternatives


namespace Fleet661.FiberEnergy

theorem bisector_dot (x y u v g : ℤ) (hg : g ≠ 0)
    (h : x^2+y^2=(x-g*u)^2+(y-g*v)^2) :
    2*(x*u+y*v)=g*(u^2+v^2) := by
  have he : g*(2*(x*u+y*v)-g*(u^2+v^2))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hg)

theorem isotropic_perpendicular {F : Type*} [Field F] (x y u v : F)
    (hu : u ≠ 0) (hn : u^2+v^2=0) (hd : x*u+y*v=0) :
    x^2+y^2=0 := by
  have he : u^2*(x^2+y^2)=0 := by
    linear_combination (x*u-y*v)*hd+y^2*hn
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hu)

theorem primitive_parameter_dvd (q u v s t r z : ℤ)
    (hbez : u*r+v*z=1) (hx : q ∣ (s-t)*u) (hy : q ∣ (s-t)*v) :
    q ∣ s-t := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*r+b*z, ?_⟩
  linear_combination r*ha+z*hb-(s-t)*hbez

theorem two_tag_pair_budget (a b : ℝ) :
    ((a+b)*(a+b-1))/4-(a+b)/4 ≤
      (a*(a-1)+b*(b-1))/2 := by
  nlinarith [sq_nonneg (a-b)]

theorem weighted_energy_budget (T W N B L r : ℝ)
    (hlo : (T/2-N/4)*L ≤ W)
    (hhi : W ≤ T*(r-L/2)+B*L) :
    T*(L-r) ≤ (N/4+B)*L := by
  nlinarith only [hlo,hhi]

theorem palette_from_energy (n K T L gap : ℝ)
    (hn : 0<n) (hK : 0<K) (hgap : 0<gap)
    (hE : n^3 ≤ K*(n^2+2*T)) (hT : T*gap ≤ 3*n^2*L/4) :
    n*gap ≤ K*(gap+3*L/2) := by
  have hh := mul_le_mul_of_nonneg_right hE (le_of_lt hgap)
  have hhh := mul_le_mul_of_nonneg_left hT (le_of_lt hK)
  by_contra! h
  have hpos := mul_pos (pow_pos hn 2) (sub_pos.mpr h)
  nlinarith only [hh,hhh,hpos]

end Fleet661.FiberEnergy

namespace Fleet661

/-- Algebraic transport of a delayed digit through two adjacent radix weights. -/
theorem quotientTree_delayedDigit {R : Type*} [CommRing R]
    (h g w w' u v : R) (hw : h * w' = g * w) :
    (u + h * v) * w' = u * w' + (g * v) * w := by
  calc
    (u + h * v) * w' = u * w' + v * (h * w') := by ring
    _ = u * w' + (g * v) * w := by rw [hw]; ring

theorem quotientTree_adjacentTransport {R : Type*} [CommRing R]
    (h g w w' c u v : R) (hw : h * w' = g * w) :
    c * w + (u + h * v) * w' = (c + g * v) * w + u * w' := by
  rw [quotientTree_delayedDigit h g w w' u v hw]
  ring

theorem quotientTree_differenceLinearization {R : Type*} [CommRing R]
    (a b h x y : R) :
    (a + h * x) - (b + h * y) = (a - b) + h * (x - y) := by
  ring

theorem quotientTree_reducedDifference {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (h a b x y : R) (hh : f h = 0) :
    f ((a + h * x) - (b + h * y)) = f a - f b := by
  simp [hh]

theorem quotientTree_branchSeparated {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (h a b c d x y z t : R) (hh : f h = 0)
    (hd : f a - f b ≠ f c - f d) :
    (a + h * x) - (b + h * y) ≠ (c + h * z) - (d + h * t) := by
  intro e
  apply hd
  simpa [hh] using congrArg f e

theorem quotientTree_fixedPinCard {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) {b : G} (hb : b ∈ B) :
    A.card ≤ ((A ×ˢ B).image fun p : G × G => p.1 - p.2).card := by
  classical
  have hi : Function.Injective (fun a : G => a - b) := by
    intro x y h
    change x - b = y - b at h
    calc
      x = (x - b) + b := (sub_add_cancel x b).symm
      _ = (y - b) + b := by rw [h]
      _ = y := sub_add_cancel y b
  calc
    A.card = (A.image fun a => a - b).card :=
      (Finset.card_image_of_injective A hi).symm
    _ ≤ ((A ×ˢ B).image fun p : G × G => p.1 - p.2).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

end Fleet661

namespace Fleet661

theorem quotientTree_binaryBoundaryThreeFour (x : ℝ) (hx : 0 ≤ x) :
    (1 + x ^ 4) ^ 3 ≤ (1 + x ^ 3 + x ^ 6) ^ 2 := by
  apply sub_nonneg.mp
  rw [show (1 + x ^ 3 + x ^ 6) ^ 2 - (1 + x ^ 4) ^ 3 =
    x ^ 3 * (2 * x ^ 2 - 3 * x + 2) * (x ^ 4 - x ^ 2 + 1) by ring]
  have ha : 0 ≤ 2 * x ^ 2 - 3 * x + 2 := by
    nlinarith [sq_nonneg (2 * x - (3 / 2 : ℝ))]
  have hb : 0 ≤ x ^ 4 - x ^ 2 + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - (1 / 2 : ℝ))]
  exact mul_nonneg (mul_nonneg (pow_nonneg hx 3) ha) hb

theorem quotientTree_separableInteger (a b c d : ℤ)
    (ha : -1 ≤ a) (ha' : a ≤ 1) (_hb : -1 ≤ b) (_hb' : b ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) (_hd : -1 ≤ d) (_hd' : d ≤ 1)
    (he : a + 3 * b = c + 3 * d) : a = c ∧ b = d := by
  omega

/- Explicit integer coefficient positivity certificate at x = 1+t.
The exact coefficients are independently computed in separable.py and separable.js. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem quotientTree_binaryBoundarySevenNinthsShifted (t : ℝ) (ht : 0 ≤ t) :
    (1 + (1 + t) ^ 9) ^ 14 ≤ (1 + (1 + t) ^ 7 + (1 + t) ^ 14) ^ 9 := by
  apply sub_nonneg.mp
  rw [show (1 + (1 + t) ^ 7 + (1 + t) ^ 14) ^ 9 - (1 + (1 + t) ^ 9) ^ 14 =
      3299 +
      207837 * t +
      7013916 * t ^ 2 +
      166406667 * t ^ 3 +
      3088839726 * t ^ 4 +
      47468563065 * t ^ 5 +
      625306330698 * t ^ 6 +
      7228010220687 * t ^ 7 +
      74554836700554 * t ^ 8 +
      694931678980217 * t ^ 9 +
      5911238282312097 * t ^ 10 +
      46247630327588277 * t ^ 11 +
      334930187176313043 * t ^ 12 +
      2257256257420722831 * t ^ 13 +
      14220443346489467712 * t ^ 14 +
      84063543598992910827 * t ^ 15 +
      467832304048132643823 * t ^ 16 +
      2458090708491795344982 * t ^ 17 +
      12223967662313964392031 * t ^ 18 +
      57661261175970581745924 * t ^ 19 +
      258496518891227323020867 * t ^ 20 +
      1103242527274906577065752 * t ^ 21 +
      4489516151829918178343829 * t ^ 22 +
      17443640863953890574937704 * t ^ 23 +
      64791783656777316980290485 * t ^ 24 +
      230319656378041010467036833 * t ^ 25 +
      784344278036927515683088152 * t ^ 26 +
      2561192849268089365289546467 * t ^ 27 +
      8025945974353393864746189867 * t ^ 28 +
      24154308303361394506967466729 * t ^ 29 +
      69860923374054784093038142191 * t ^ 30 +
      194306003080279387104202447437 * t ^ 31 +
      519993218229211956631939534809 * t ^ 32 +
      1339661074729603567268937956934 * t ^ 33 +
      3324184354791880229878647751773 * t ^ 34 +
      7948001241752365946546289644616 * t ^ 35 +
      18318394123707929016505081801361 * t ^ 36 +
      40713001164913785148424132509626 * t ^ 37 +
      87285383721336328247308431476781 * t ^ 38 +
      180570580802799096435729665868420 * t ^ 39 +
      360556052755579913684832692541327 * t ^ 40 +
      695075400067158896871232661747499 * t ^ 41 +
      1293980926578027572656458646160607 * t ^ 42 +
      2326779914799764629582595099563689 * t ^ 43 +
      4042039801194736157484291581970894 * t ^ 44 +
      6784882269611443211246820170306735 * t ^ 45 +
      11006564107448070447359056535607237 * t ^ 46 +
      17258110653513816045602533704471777 * t ^ 47 +
      26159198310245218350424112138636325 * t ^ 48 +
      38335100373974005746364765464662052 * t ^ 49 +
      54319393470697353250187166556766721 * t ^ 50 +
      74428370738957798389380069176803380 * t ^ 51 +
      98623570833546739566875594409592845 * t ^ 52 +
      126388953316870085206109882323833822 * t ^ 53 +
      156655479532600149883699977652905571 * t ^ 54 +
      187804671878776160691115876447091622 * t ^ 55 +
      217772045316597268901696293714452138 * t ^ 56 +
      244251787107450203004550499840644635 * t ^ 57 +
      264979626202299063601854147516061455 * t ^ 58 +
      278047999475014750830753834191505831 * t ^ 59 +
      282193617801183107663601879742610265 * t ^ 60 +
      276997775850863968936856431235232195 * t ^ 61 +
      262955631949345360089777895864520517 * t ^ 62 +
      241398677325454774752963556877065699 * t ^ 63 +
      214287153065392992850254856727056770 * t ^ 64 +
      183917118691576273044803835542922999 * t ^ 65 +
      152602607135770963074148729423577337 * t ^ 66 +
      122393221678396974473641334643083379 * t ^ 67 +
      94873031843745651668297608692782727 * t ^ 68 +
      71063210782312674000211205049176091 * t ^ 69 +
      51425918657740993818984214283279514 * t ^ 70 +
      35947160367528548561368558556199627 * t ^ 71 +
      24265748727475708370143301839856421 * t ^ 72 +
      15814715974025032174185219765630114 * t ^ 73 +
      9948325315426398149806647925627023 * t ^ 74 +
      6038533643740111894533362497707552 * t ^ 75 +
      3535633025240983294804906528300005 * t ^ 76 +
      1996213056519782460330048946674654 * t ^ 77 +
      1086396544818252158570888278846194 * t ^ 78 +
      569687337632257997671073259551826 * t ^ 79 +
      287715169804191686651461421204325 * t ^ 80 +
      139882607315128922776605430061663 * t ^ 81 +
      65436591622366527879834402210144 * t ^ 82 +
      29437316093311240451838410057841 * t ^ 83 +
      12727499136782428499912111516151 * t ^ 84 +
      5285459759849339282986153416183 * t ^ 85 +
      2106803550596013619855202543013 * t ^ 86 +
      805473324262479848302674236253 * t ^ 87 +
      295137233293957264465042530015 * t ^ 88 +
      103556138960126203531200113184 * t ^ 89 +
      34762495532105709654439847421 * t ^ 90 +
      11153256190119386763739244478 * t ^ 91 +
      3416531081512027179533604282 * t ^ 92 +
      998069170476843012504778836 * t ^ 93 +
      277704624418270853177942820 * t ^ 94 +
      73495469191175410519870380 * t ^ 95 +
      18473416266702456378412191 * t ^ 96 +
      4402881764775986970679803 * t ^ 97 +
      993243714201707517697023 * t ^ 98 +
      211666433347538676452981 * t ^ 99 +
      42519215681810410372830 * t ^ 100 +
      8031805494543374605425 * t ^ 101 +
      1422901641568829196957 * t ^ 102 +
      235706050768208763015 * t ^ 103 +
      36386257526247152979 * t ^ 104 +
      5214542672162629470 * t ^ 105 +
      690737556766667256 * t ^ 106 +
      84148422991133382 * t ^ 107 +
      9372949301794407 * t ^ 108 +
      948015500239962 * t ^ 109 +
      86356808165250 * t ^ 110 +
      7014413727174 * t ^ 111 +
      501811450380 * t ^ 112 +
      31127181813 * t ^ 113 +
      1640093637 * t ^ 114 +
      71371755 * t ^ 115 +
      2462733 * t ^ 116 +
      63175 * t ^ 117 +
      1071 * t ^ 118 +
      9 * t ^ 119 by ring]
  positivity

end Fleet661

namespace Fleet661Sidon

-- Scalar interface used in the weighted merging argument.
theorem merge_diagonal_max {m a b c d e : ℝ}
    (ha : a ≤ m) (hb : b ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : e ≤ max a b + c + d) :
    max m e ≤ m + c + d := by
  have hmax : max a b ≤ m := max_le ha hb
  apply max_le
  · linarith
  · linarith

theorem merge_total_bound {m a b c d e f g h : ℝ}
    (ha : a ≤ m) (hb : b ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : e ≤ max a b + c + d) (hf : f ≤ g + h) :
    max m e + f ≤ m + c + d + g + h := by
  have hm := merge_diagonal_max ha hb hc hd he
  linarith

-- The lower-rate recurrence only needs this nonnegative scalar estimate.
theorem four_symbol_offdiag_step (o z₂ z₄ : ℕ) :
    7 * o ≤ 7 * o + 10 * z₂ + 12 * z₄ := by omega

theorem four_symbol_two_step (o z₂ z₄ : ℕ) :
    59 * o ≤ 7 * (7 * o + 10 * z₂ + 12 * z₄) + 10 * o + 12 * (z₂ + z₄) := by omega

-- Characteristic equations and exact bracket signs for the transfer matrices.
theorem ternary_charpoly_bracket :
    (390 : ℚ)^4 - 400 * 390^3 + 10000 * 390^2 - 2000000 * 390 -
        200000000 < 0 ∧
    0 < (392 : ℚ)^4 - 400 * 392^3 + 10000 * 392^2 - 2000000 * 392 -
        200000000 := by norm_num

theorem quaternary_charpoly_bracket :
    (838 : ℚ)^3 - 800 * 838^2 - 30000 * 838 - 2000000 < 0 ∧
    0 < (839 : ℚ)^3 - 800 * 839^2 - 30000 * 839 - 2000000 := by norm_num

end Fleet661Sidon

namespace Fleet661.MixedBisectors

/-- Isotropic perpendicular identity in a residue ring, using an explicit inverse. -/
theorem norm_zero_of_primitive_isotropic_dot {R : Type*} [CommRing R]
    (x y u v z : R) (hx : x*z=1)
    (hn : x^2+y^2=0) (hd : x*u+y*v=0) :
    u^2+v^2=0 := by
  have he : x^2*(u^2+v^2)=0 := by
    linear_combination (x*u-y*v)*hd+v^2*hn
  calc
    u^2+v^2 = (x*z)^2*(u^2+v^2) := by rw [hx]; ring
    _ = z^2*(x^2*(u^2+v^2)) := by ring
    _ = 0 := by rw [he]; ring

theorem secant_norm_divisor (g u v J I : ℤ)
    (hg : J ∣ g) (hn : I ∣ u^2+v^2) :
    J^2*I ∣ (g*u)^2+(g*v)^2 := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hn
  refine ⟨a^2*b, ?_⟩
  rw [ha]
  calc
    (J*a*u)^2+(J*a*v)^2 = J^2*a^2*(u^2+v^2) := by ring
    _ = J^2*I*(a^2*b) := by rw [hb]; ring

theorem mixed_weighted_budget (E W N B T U V r : ℝ)
    (hlo : (E/2-N/4)*T ≤ W)
    (hhi : W ≤ E*(r-U-V/2-T/2)+B*(T+U/2)) :
    E*(U+V/2+T-r) ≤ N*T/4+B*(T+U/2) := by
  nlinarith only [hlo,hhi]

theorem mixed_palette_from_energy (n K E gap t u : ℝ)
    (hn : 0<n) (hK : 0<K) (hgap : 0<gap)
    (hE : n^3 ≤ K*(n^2+2*E))
    (hT : E*gap ≤ n^2*t/4+n*(n-1)/2*(t+u/2)) :
    n^2*gap ≤ K*(n*gap+(3*n/2-1)*t+(n-1)*u/2) := by
  have hh := mul_le_mul_of_nonneg_right hE (le_of_lt hgap)
  have hhh := mul_le_mul_of_nonneg_left hT (le_of_lt hK)
  by_contra! h
  have hpos := mul_pos hn (sub_pos.mpr h)
  nlinarith only [hh,hhh,hpos]

/-- Abstract parity-word recurrence with a nonflipping and b flipping choices. -/
def parityCount (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | k+1 =>
    (a*(parityCount a b k).1+b*(parityCount a b k).2,
     b*(parityCount a b k).1+a*(parityCount a b k).2)

theorem parityCount_sum (a b : ℤ) (k : ℕ) :
    (parityCount a b k).1+(parityCount a b k).2=(a+b)^k := by
  induction k with
  | zero => simp [parityCount]
  | succ k ih =>
    change (a*(parityCount a b k).1+b*(parityCount a b k).2)+
      (b*(parityCount a b k).1+a*(parityCount a b k).2)=(a+b)^(k+1)
    rw [pow_succ]
    linear_combination (a+b)*ih

theorem parityCount_diff (a b : ℤ) (k : ℕ) :
    (parityCount a b k).1-(parityCount a b k).2=(a-b)^k := by
  induction k with
  | zero => simp [parityCount]
  | succ k ih =>
    change (a*(parityCount a b k).1+b*(parityCount a b k).2)-
      (b*(parityCount a b k).1+a*(parityCount a b k).2)=(a-b)^(k+1)
    rw [pow_succ]
    linear_combination (a-b)*ih

theorem parityCount_even_twice (a b : ℤ) (k : ℕ) :
    2*(parityCount a b k).1=(a+b)^k+(a-b)^k := by
  linear_combination parityCount_sum a b k+parityCount_diff a b k

theorem parityCount_odd_twice (a b : ℤ) (k : ℕ) :
    2*(parityCount a b k).2=(a+b)^k-(a-b)^k := by
  linear_combination parityCount_sum a b k-parityCount_diff a b k

theorem ternary_even_twice (k : ℕ) :
    2*(parityCount 1 2 k).1=(3:ℤ)^k+(-1:ℤ)^k := by
  simpa using parityCount_even_twice 1 2 k

theorem signed_triangle_vector_count_twice (k : ℕ) :
    2*(parityCount 3 4 k).2=(7:ℤ)^k-(-1:ℤ)^k := by
  simpa using parityCount_odd_twice 3 4 k

end Fleet661.MixedBisectors

namespace Fleet661.CoupledPairs

def words : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun w => w.1 ≠ w.2)

def bit (w : Fin 3 × Fin 3) : Bool :=
  decide ((w.2.val + 3 - w.1.val) % 3 = 2)

def edges (b : Bool) : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  (words.product words).filter (fun e => (bit e.1 != bit e.2) = b)

def lineDiffs (b : Bool) : Finset (ℤ × ℤ) :=
  (edges b).image (fun e =>
    ((e.1.1.val : ℤ) - e.2.1.val, (e.1.2.val : ℤ) - e.2.2.val))

def digit (i : Fin 3) : ℤ × ℤ :=
  if i.val = 0 then (0,0) else if i.val = 1 then (1,0) else (0,1)

def subDigit (i j : Fin 3) : ℤ × ℤ :=
  ((digit i).1 - (digit j).1, (digit i).2 - (digit j).2)

def triangleDiffs (b : Bool) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (edges b).image (fun e => (subDigit e.1.1 e.2.1, subDigit e.1.2 e.2.2))

def supportWeight4 {T : Type*} [DecidableEq T] [Zero T] (d : T × T) : ℕ :=
  (if d.1 = 0 then 2 else 1) * (if d.2 = 0 then 2 else 1)

theorem balanced_local :
    (words.filter (fun w => bit w = false)).card = 3 ∧
    (words.filter (fun w => bit w = true)).card = 3 := by decide

theorem line_local_counts :
    (lineDiffs false).card = 7 ∧ (lineDiffs true).card = 12 ∧
      ((lineDiffs false) ∩ (lineDiffs true)).card = 0 := by decide

theorem triangle_local_counts :
    (triangleDiffs false).card = 13 ∧ (triangleDiffs true).card = 18 ∧
      ((triangleDiffs false) ∩ (triangleDiffs true)).card = 0 := by decide

theorem line_local_weight :
    (∑ d ∈ lineDiffs false, supportWeight4 d) = 10 ∧
    (∑ d ∈ lineDiffs true, supportWeight4 d) = 20 := by decide

theorem triangle_local_weight :
    (∑ d ∈ triangleDiffs false, supportWeight4 d) = 16 ∧
    (∑ d ∈ triangleDiffs true, supportWeight4 d) = 30 := by decide

theorem line_one_flip (w : Fin 3 × Fin 3) (h : w ∈ words) :
    ∃ v ∈ words, bit w ≠ bit v ∧
      ((w.1.val : ℤ) - v.1.val)^2 + ((w.2.val : ℤ) - v.2.val)^2 = 1 := by
  revert h
  revert w
  decide

theorem norm_mul (a b c d : ℤ) :
    (a*c-b*d)^2+(a*d+b*c)^2=(a^2+b^2)*(c^2+d^2) := by ring

theorem omitted_factor_norm (L p m a b c d : ℤ)
    (hL : L = (a*c-b*d)^2+(a*d+b*c)^2)
    (hp : p = a^2+b^2) (hm : m = c^2+d^2) : L = p*m := by
  rw [hL,hp,hm,norm_mul]

end Fleet661.CoupledPairs

namespace Fleet661.CoupledPairs

def rotateDigit (d : ℤ × ℤ) : ℤ × ℤ := (-d.2,d.1)

def rotatePair (d : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (rotateDigit d.1, rotateDigit d.2)

theorem triangle_rotation_local :
    ((triangleDiffs false).filter (fun d => rotatePair d ∈ triangleDiffs false)).card = 1 ∧
    ((triangleDiffs false).filter (fun d => rotatePair d ∈ triangleDiffs true)).card = 0 ∧
    ((triangleDiffs true).filter (fun d => rotatePair d ∈ triangleDiffs false)).card = 0 ∧
    ((triangleDiffs true).filter (fun d => rotatePair d ∈ triangleDiffs true)).card = 12 := by decide

theorem line_vectors_twice (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount 7 12 b).2 =
      (19:ℤ)^b-(-5:ℤ)^b := by
  simpa using Fleet661.MixedBisectors.parityCount_odd_twice 7 12 b

theorem triangle_vectors_twice (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount 13 18 b).2 =
      (31:ℤ)^b-(-5:ℤ)^b := by
  simpa using Fleet661.MixedBisectors.parityCount_odd_twice 13 18 b

theorem triangle_rotatable_twice (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount 1 12 b).2 =
      (13:ℤ)^b-(-11:ℤ)^b := by
  simpa using Fleet661.MixedBisectors.parityCount_odd_twice 1 12 b

end Fleet661.CoupledPairs

namespace Fleet661.ZigzagSieve

def bitValue (e : Bool) : ℤ := if e then 1 else 0

def zigWord (q : ℕ) (w : Fin q × Bool) : ℤ × ℤ :=
  ((w.1.val : ℤ) + bitValue w.2, w.1.val)

def zigDiff (q : ℕ) (e : (Fin q × Bool) × (Fin q × Bool)) : ℤ × ℤ :=
  ((zigWord q e.1).1 - (zigWord q e.2).1,
   (zigWord q e.1).2 - (zigWord q e.2).2)

def zigFiber (q : ℕ) (d : ℤ × ℤ) :
    Finset ((Fin q × Bool) × (Fin q × Bool)) :=
  Finset.univ.filter (fun e => zigDiff q e = d)

theorem odd_bit_pair_unique (a b c d : Bool)
    (h : bitValue a - bitValue b = bitValue c - bitValue d)
    (hn : bitValue a - bitValue b ≠ 0) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bitValue] at *

/-- At most q ordered representations of any local odd difference. -/
theorem odd_fiber_card (q : ℕ) (d : ℤ × ℤ) (hodd : d.1 ≠ d.2) :
    (zigFiber q d).card ≤ q := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin q)).card := by
      apply Finset.card_le_card_of_injOn
        (fun e : (Fin q × Bool) × (Fin q × Bool) => e.1.1)
      · intro e _
        exact Finset.mem_univ _
      · intro x hx y hy hxy
        have hx' : zigDiff q x = d := (Finset.mem_filter.mp hx).2
        have hy' : zigDiff q y = d := (Finset.mem_filter.mp hy).2
        have h2x := congrArg Prod.snd hx'
        have h2y := congrArg Prod.snd hy'
        change (x.1.1.val : ℤ) - x.2.1.val = d.2 at h2x
        change (y.1.1.val : ℤ) - y.2.1.val = d.2 at h2y
        change x.1.1 = y.1.1 at hxy
        have hidx : x.2.1 = y.2.1 := by
          apply Fin.ext
          rw [hxy] at h2x
          omega
        have h1x := congrArg Prod.fst hx'
        have h1y := congrArg Prod.fst hy'
        change (x.1.1.val : ℤ) + bitValue x.1.2 -
          ((x.2.1.val : ℤ) + bitValue x.2.2) = d.1 at h1x
        change (y.1.1.val : ℤ) + bitValue y.1.2 -
          ((y.2.1.val : ℤ) + bitValue y.2.2) = d.1 at h1y
        have hbx : bitValue x.1.2 - bitValue x.2.2 = d.1 - d.2 := by
          linarith only [h1x,h2x]
        have hby : bitValue y.1.2 - bitValue y.2.2 = d.1 - d.2 := by
          linarith only [h1y,h2y]
        have hn : bitValue x.1.2 - bitValue x.2.2 ≠ 0 := by
          rw [hbx]
          exact sub_ne_zero.mpr hodd
        have hb := odd_bit_pair_unique x.1.2 x.2.2 y.1.2 y.2.2
          (hbx.trans hby.symm) hn
        exact Prod.ext (Prod.ext hxy hb.1) (Prod.ext hidx hb.2)
    _ = q := by simp

def localDiffs (q : ℕ) (flip : Bool) : Finset (ℤ × ℤ) :=
  ((Finset.univ : Finset ((Fin q × Bool) × (Fin q × Bool))).filter
    (fun e => (e.1.2 != e.2.2) = flip)).image (zigDiff q)

theorem local_counts_three :
    (localDiffs 3 false).card = 5 ∧ (localDiffs 3 true).card = 10 ∧
    ((localDiffs 3 false) ∩ (localDiffs 3 true)).card = 0 := by decide

theorem local_counts_four :
    (localDiffs 4 false).card = 7 ∧ (localDiffs 4 true).card = 14 ∧
    ((localDiffs 4 false) ∩ (localDiffs 4 true)).card = 0 := by decide

theorem local_counts_five :
    (localDiffs 5 false).card = 9 ∧ (localDiffs 5 true).card = 18 ∧
    ((localDiffs 5 false) ∩ (localDiffs 5 true)).card = 0 := by decide

theorem parity_vectors_twice (q : ℤ) (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount (2*q-1) (4*q-2) b).2 =
      (6*q-3)^b-(-(2*q-1))^b := by
  have hs : (2*q-1)+(4*q-2)=6*q-3 := by ring
  have hd : (2*q-1)-(4*q-2)=-(2*q-1) := by ring
  rw [Fleet661.MixedBisectors.parityCount_odd_twice,hs,hd]

/-- Exact scalar merger from the phase sweep, not a formal Gram equality. -/
theorem pinned_exception_95 :
    ((161 : ℤ)-(-98))^2+((-105 : ℤ)-(-191))^2 = 74477 ∧
    ((161 : ℤ)-100)^2+((-105 : ℤ)-161)^2 = 74477 ∧
    (1:ℤ)^2+0^2+(-2)^2+(-2)^2 ≠ 1^2+1^2+0^2+1^2 := by norm_num

theorem pinned_exception_78 :
    (1014:ℤ)^2+(-1349)^2 = 2847997 ∧
    (1566:ℤ)^2+629^2 = 2847997 ∧
    (1:ℤ)*1 ≠ 3*2 := by norm_num

theorem witness_weights_95 :
    (163:ℤ)^2+74^2 = 32045 ∧ (-178:ℤ)^2+19^2 = 32045 ∧
    (-2:ℤ)^2+(-179)^2 = 32045 ∧ (-46:ℤ)^2+173^2 = 32045 := by norm_num

/-- The norm of a cleared signed relation in two real coordinates. -/
theorem relation_norm_bound (x y r : ℝ)
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    x^2+y^2 ≤ 2*r^2 := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have h1 := mul_nonneg (sub_nonneg.mpr hx'.2) (by linarith only [hx'.1] : 0 ≤ r+x)
  have h2 := mul_nonneg (sub_nonneg.mpr hy'.2) (by linarith only [hy'.1] : 0 ≤ r+y)
  nlinarith only [h1,h2]

end Fleet661.ZigzagSieve

namespace Fleet661SquareCore

def sqNorm (x y : ℤ) : ℤ := x^2 + y^2

theorem sqNorm_mul (a b c d : ℤ) :
    sqNorm (a*c-b*d) (a*d+b*c) = sqNorm a b * sqNorm c d := by
  unfold sqNorm
  ring

theorem triple_collision :
    sqNorm (-209-103) (-171-(-230)) = 100825 ∧
    sqNorm (-209-106) (-171-(-131)) = 100825 ∧
    sqNorm (-209-74) (-171-(-27)) = 100825 := by
  norm_num [sqNorm]

def digit (n j : ℕ) : ℤ := (Int.ofNat ((n / 3^(5-j)) % 3)) - 1

def seedPoint (n : ℕ) : ℤ × ℤ :=
  (80*digit n 0-3*digit n 1+60*digit n 2-53*digit n 3+72*digit n 4-35*digit n 5,
   3*digit n 0+80*digit n 1+53*digit n 2+60*digit n 3+35*digit n 4+72*digit n 5)

def seedDist (a b : ℕ) : ℤ :=
  sqNorm ((seedPoint a).1-(seedPoint b).1) ((seedPoint a).2-(seedPoint b).2)

def diagonal (a b : ℕ) : ℤ :=
  ((List.range 6).map fun j => (digit a j-digit b j)^2).sum

def idsA : List ℕ := [24,30,42,44,52,66,70,72,114,120,144,156,172,190,192,198,204,218,228,234,268,286,294,314,414,434,442,460,494,500,510,524,530,536,538,556,572,584,608,614,656,658,662,676,684,686,698,704]
def idsB : List ℕ := [25,33,39,43,51,63,71,75,111,123,147,153,171,191,195,199,201,217,225,237,267,287,295,313,415,433,441,461,491,503,511,527,529,533,537,557,575,581,605,617,653,657,665,677,685,689,695,703]

def witnessA : List (ℕ × ℕ × ℕ) :=
  [(24,43,171),(30,63,491),(42,75,503),(44,25,191),(52,71,199),(66,33,527),(70,51,217),(72,39,533),
   (114,147,575),(120,153,581),(144,111,605),(156,123,617),(172,191,25),(190,171,43),(192,217,653),(198,217,51),
   (204,237,665),(218,199,71),(228,195,689),(234,201,695),(268,287,415),(286,267,433),(294,313,441),(314,295,461),
   (414,433,267),(434,415,287),(442,461,295),(460,441,313),(494,527,33),(500,533,39),(510,529,657),(524,491,63),
   (530,511,677),(536,503,75),(538,557,685),(556,537,703),(572,605,111),(584,617,123),(608,575,147),(614,581,153),
   (656,689,195),(658,653,511),(662,695,201),(676,657,529),(684,703,537),(686,653,225),(698,665,237),(704,685,557)]

def witnessB : List (ℕ × ℕ × ℕ) :=
  [(25,44,172),(33,66,494),(39,72,500),(43,24,190),(51,70,198),(63,30,524),(71,52,218),(75,42,536),
   (111,144,572),(123,156,584),(147,114,608),(153,120,614),(171,190,24),(191,172,44),(195,228,656),(199,218,52),
   (201,234,662),(217,192,70),(225,192,686),(237,204,698),(267,286,414),(287,268,434),(295,314,442),(313,294,460),
   (415,434,268),(433,414,286),(441,460,294),(461,442,314),(491,524,30),(503,536,42),(511,530,658),(527,494,66),
   (529,510,676),(533,500,72),(537,556,684),(557,538,704),(575,608,114),(581,614,120),(605,572,144),(617,584,156),
   (653,658,192),(657,676,510),(665,698,204),(677,658,530),(685,704,538),(689,656,228),(695,662,234),(703,684,556)]

def checkWitness (S : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  S.contains t.2.1 && S.contains t.2.2 &&
  decide (seedDist t.1 t.2.1 = 10309 ∧ diagonal t.1 t.2.1 = 3 ∧
    seedDist t.1 t.2.2 = 10309 ∧ diagonal t.1 t.2.2 = 9)

theorem seed_sizes : idsA.length = 48 ∧ idsB.length = 48 := by decide

theorem seed_pin_lists :
    witnessA.map Prod.fst = idsA ∧ witnessB.map Prod.fst = idsB := by decide

theorem seed_A_witnesses : witnessA.all (checkWitness idsB) = true := by decide

theorem seed_B_witnesses : witnessB.all (checkWitness idsA) = true := by decide

theorem seed_points_distinct : ((idsA ++ idsB).map seedPoint).Nodup := by decide

theorem energy_numeric :
    (2*71712 : ℕ) < 96^3 ∧ (2*21696 : ℕ) < 64^3 ∧
    (2*6048 : ℕ) < 32^3 ∧ (2*4128 : ℕ) < 32^3 := by norm_num

end Fleet661SquareCore

namespace W32TwoBlock

-- Scalar coordinate identities for the ordinary Gaussian argument.
-- Research-only: not a proof of Erdos661.erdos_661.

theorem norm_product (a b x y : ℤ) :
    (a*x-b*y)^2+(a*y+b*x)^2 = (a^2+b^2)*(x^2+y^2) := by
  ring

theorem two_block_label (a b x y u v : ℤ) :
    (a*x-b*y+a*u+b*v)^2+(a*y+b*x+a*v-b*u)^2 =
      (a^2+b^2)*(x^2+y^2+u^2+v^2) +
      2*((a^2-b^2)*(x*u+y*v)-2*a*b*(y*u-x*v)) := by
  ring

theorem norm_pair_product (x y u v : ℤ) :
    (x*u+y*v)^2+(y*u-x*v)^2 = (x^2+y^2)*(u^2+v^2) := by
  ring

theorem same_sum_product (x y u v : ℤ)
    (hs : x+y=u+v) (hp : x*y=u*v) : x=u ∨ x=v := by
  have h : (x-u)*(x-v)=0 := by nlinarith [congrArg (fun z : ℤ => x*z) hs]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem even_norm_reduction (x y : ℤ) :
    (x+y)^2+(x-y)^2=2*(x^2+y^2) := by
  ring

theorem double_coordinates (x y : ℤ) :
    (2*x)^2+(2*y)^2=4*(x^2+y^2) := by
  ring

end W32TwoBlock

namespace W32OrientationSieve

-- Elementary algebraic interfaces; the analytic sieve is NOT formalized here.
theorem norm_two_block (a b x y u v : ℤ) :
    (a*x-b*y+a*u+b*v)^2+(a*y+b*x+a*v-b*u)^2 =
      (a^2+b^2)*(x^2+y^2+u^2+v^2) +
      2*((a^2-b^2)*(x*u+y*v)-2*a*b*(y*u-x*v)) := by ring

theorem small_kernel (x y : ℤ) (h : x^2+y^2 < 4) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have bound (z : ℤ) (hz : z^2 < 4) : -1 ≤ z ∧ z ≤ 1 := by
    constructor
    · by_contra! hn
      have hp : 0 ≤ (-z-2)*(-z+2) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp,hz]
    · by_contra! hn
      have hp : 0 ≤ (z-2)*(z+2) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp,hz]
  have hx : x^2 < 4 := by nlinarith only [h,sq_nonneg y]
  have hy : y^2 < 4 := by nlinarith only [h,sq_nonneg x]
  exact ⟨(bound x hx).1,(bound x hx).2,(bound y hy).1,(bound y hy).2⟩

theorem exponent_choices (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    omega

theorem one_component (e a b : ℕ) (hs : a+b=e) (ha : a=0) : b=e := by omega

theorem discriminant (x y u v : ℤ) :
    (x^2+y^2+u^2+v^2)^2-4*((x*u+y*v)^2+(y*u-x*v)^2) =
    (x^2+y^2-u^2-v^2)^2 := by ring

end W32OrientationSieve

namespace W32TwoCutoff

open scoped BigOperators

theorem product_lower (l1 l2 f1 f2 u1 u2 : ℝ)
    (hl1 : l1 ≤ f1) (hl2 : l2 ≤ f2)
    (hf1 : f1 ≤ u1) (hf2 : f2 ≤ u2)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    l1*u2+u1*l2-u1*u2 ≤ f1*f2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hl1) hu2
  have h2 := mul_nonneg hu1 (sub_nonneg.mpr hl2)
  have h3 := mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hf2)
  nlinarith only [h1,h2,h3]

theorem product_upper (f1 f2 u1 u2 : ℝ)
    (h1 : f1 ≤ u1) (h2 : f2 ≤ u2)
    (hf2 : 0 ≤ f2) (hu1 : 0 ≤ u1) :
    f1*f2 ≤ u1*u2 := mul_le_mul h1 h2 hf2 hu1

theorem product_mean_lower (e v1 v2 l1 l2 u1 u2 : ℝ)
    (he : 0 ≤ e) (he4 : 4*e ≤ 1)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (hvu1 : v1 ≤ u1) (hvu2 : v2 ≤ u2)
    (hlu1 : (1-e)*v1 ≤ l1) (hlu2 : (1-e)*v2 ≤ l2)
    (huv1 : u1 ≤ (1+e)*v1) (huv2 : u2 ≤ (1+e)*v2) :
    (1-4*e)*v1*v2 ≤ l1*u2+u1*l2-u1*u2 := by
  have hu1 : 0 ≤ u1 := hv1.trans hvu1
  have hu2 : 0 ≤ u2 := hv2.trans hvu2
  have hd1 : u1-l1 ≤ 2*e*u1 := by
    nlinarith only [hlu1,huv1,mul_nonneg he (sub_nonneg.mpr hvu1)]
  have hd2 : u2-l2 ≤ 2*e*u2 := by
    nlinarith only [hlu2,huv2,mul_nonneg he (sub_nonneg.mpr hvu2)]
  have h1 := mul_nonneg (sub_nonneg.mpr hd1) hu2
  have h2 := mul_nonneg hu1 (sub_nonneg.mpr hd2)
  have hprod : v1*v2 ≤ u1*u2 := mul_le_mul hvu1 hvu2 hv2 hu1
  have h3 := mul_nonneg (sub_nonneg.mpr he4) (sub_nonneg.mpr hprod)
  nlinarith only [h1,h2,h3]

theorem fourier_difference_bound {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) (χ : ι → ℂ)
    (h : ∀ i, g i ≤ f i) (hc : ∀ i, ‖χ i‖ ≤ 1) :
    ‖∑ i, (f i-g i) • χ i‖ ≤ ∑ i, (f i-g i) := by
  classical
  calc
    _ ≤ ∑ i, ‖(f i-g i) • χ i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h i))]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr (h i))

theorem strip_norm (a b x y e f : ℤ) :
    (2*a*x+a*e+b*f)^2+(2*a*y+a*f-b*e)^2 =
    4*a^2*(x^2+y^2)+(a^2+b^2)*(e^2+f^2)+
      4*a*(x*(a*e+b*f)+y*(a*f-b*e)) := by ring

theorem primitive_label_witness (a b : ℤ) :
    (3*a)^2+b^2-(a^2+b^2)=8*a^2 := by ring

theorem offset_nonzero (e f : ℤ) (h : (e+f)%2=1) : e≠0 ∨ f≠0 := by omega

end W32TwoCutoff

namespace W32PrivateScalar

open scoped BigOperators

theorem local_norm_mod (w q x y u v : ℤ) :
    q ∣ ((w*x+q*u)^2+(w*y+q*v)^2)-w^2*(x^2+y^2) := by
  refine ⟨2*w*x*u+2*w*y*v+q*(u^2+v^2), ?_⟩
  ring

theorem vertical_circle (x y z : ℤ)
    (h : x^2+y^2=x^2+z^2) : y=z ∨ y = -z := by
  have hp : (y-z)*(y+z)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hp with h1 | h2
  · left
    linarith
  · right
    linarith

theorem diagonal_circle (x y u v : ℤ)
    (hs : x+y=u+v) (hn : x^2+y^2=u^2+v^2) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have hp : (x-u)*(x-v)=0 := by
    have h1 : y=u+v-x := by linarith
    rw [h1] at hn
    nlinarith only [hn]
  rcases mul_eq_zero.mp hp with h1 | h2
  · left
    have hx : x=u := by linarith
    exact ⟨hx, by linarith⟩
  · right
    have hx : x=v := by linarith
    exact ⟨hx, by linarith⟩

theorem square_plus_one (k l : ℤ) (hk : 0≤k) (hl : 0≤l)
    (h : k^2=l^2+1) : k=1 ∧ l=0 := by
  have hlt : l<k := by
    by_contra! hle
    have hp := mul_nonneg (sub_nonneg.mpr hle) (show 0≤l+k by linarith)
    nlinarith only [hp,h]
  have hstep : l+1≤k := by omega
  have hp := mul_nonneg (show 0≤k-(l+1) by linarith) (show 0≤k+l+1 by linarith)
  have hl0 : l=0 := by nlinarith only [hp,h,hl]
  subst l
  have hh : (k-1)*(k+1)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hh with h1 | h2
  · exact ⟨by linarith, rfl⟩
  · omega

theorem side_three_product : (2:ℕ)^171 < 3^108 := by decide

theorem strip_moment_lower (q : ℝ) (hq : 3 ≤ q) :
    (1:ℝ)/36 ≤ (5/12)*(1-1/q^2)-(7/6)*(q-1)/q^2-1/(4*q) := by
  have hq0 : 0 < q := by linarith
  have hn : 0 ≤ (q-3)*(14*q-9)/(36*q^2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  calc
    (1:ℝ)/36 ≤ 1/36+(q-3)*(14*q-9)/(36*q^2) := by linarith
    _ = _ := by
      field_simp [ne_of_gt hq0]
      ring

theorem weighted_line_average {ι : Type*} [Fintype ι]
    (lam counts : ι → ℝ) (K : ℝ)
    (hl : ∀ i, 0≤lam i) (hs : ∑ i, lam i = 1)
    (hc : ∀ i, counts i ≤ 2*K) :
    ∑ i, lam i*counts i ≤ 2*K := by
  classical
  calc
    ∑ i, lam i*counts i ≤ ∑ i, lam i*(2*K) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hl i)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem capacity_weight (m r lam : ℝ) (hr : 0<r) (hm : m≤r)
    (hl : 0≤lam) : m*(lam/r) ≤ lam := by
  calc
    m*(lam/r) ≤ r*(lam/r) := mul_le_mul_of_nonneg_right hm (div_nonneg hl hr.le)
    _ = lam := by field_simp [ne_of_gt hr]

end W32PrivateScalar

namespace W32ExceptionalTriple

theorem moduli_difference (T k : ℤ) :
    ((T+k)^2+T^2)-((T-k)^2+T^2)=4*T*k := by ring

theorem moduli_product (T k : ℤ) :
    ((T-k)^2+T^2)*((T+k)^2+T^2)=4*T^4+k^4 := by ring

theorem gram_reduction (T k a b c : ℤ) :
    a*((T+k)^2+T^2)+b*((T-k)^2+T^2)+c*T =
      (a+b)*(2*T^2+k^2)+(2*k*(a-b)+c)*T := by ring

theorem cross_equal (T k : ℤ) :
    let q2 := (T-k)^2+T^2
    let q3 := (T+k)^2+T^2
    let a := q2*q3
    let b := T*q3
    let c := T*q2
    (2*k*(b-c))^2+(-a-k*(b-c))^2 =
      (-a+k*(b-c))^2+(2*k*(b+c))^2 := by
  dsimp
  ring

theorem cross_formula (T k : ℤ) :
    let q2 := (T-k)^2+T^2
    let q3 := (T+k)^2+T^2
    let a := q2*q3
    let b := T*q3
    let c := T*q2
    (2*k*(b-c))^2+(-a-k*(b-c))^2 =
      (8*T^2*k^2)^2+(2*T^2+k^2)^4 := by
  dsimp
  ring

theorem cross_mod_k (T k : ℤ) :
    k ∣ ((8*T^2*k^2)^2+(2*T^2+k^2)^4)-16*T^8 := by
  refine ⟨64*T^4*k^3+32*T^6*k+24*T^4*k^3+8*T^2*k^5+k^7, ?_⟩
  ring

end W32ExceptionalTriple


namespace W32APResidues

theorem partial_fraction (a d i j : ℚ) (hd : d ≠ 0) (hij : j ≠ i)
    (hi : a + i*d ≠ 0) (hj : a + j*d ≠ 0) :
    1 / ((a+i*d)*(a+j*d)) =
      (1/(a+i*d)-1/(a+j*d))/(d*(j-i)) := by
  have hz : d*(j-i) ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr hij)
  have he : a+j*d = (a+i*d)+d*(j-i) := by ring
  have hf (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz' : z ≠ 0)
      (hh : y = x+z) : 1/(x*y) = (1/x-1/y)/z := by
    field_simp [hx, hy, hz']
    linarith
  exact hf (a+i*d) (a+j*d) (d*(j-i)) hi hj hz he

theorem four_row_conservation (g01 g02 g03 g12 g13 g23 : ℤ) :
    (6*g01+3*g02+2*g03) + (-6*g01+6*g12+3*g13) +
    (-3*g02-6*g12+6*g23) + (-2*g03-3*g13-6*g23) = 0 := by ring

theorem local_energy_threshold (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/9) :
    (2+x)^2 ≤ (19/9)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 1/9-x by linarith)
    (show 0 ≤ 37/9+x by linarith)]

def sqDist (a b : ℤ × ℤ) : ℤ := (a.1-b.1)^2+(a.2-b.2)^2

theorem attained_witness :
    sqDist (40060719543,26163207962) (26163207962,0) =
      877654279006889313005 ∧
    sqDist (40060719543,26163207962) (13349829949,13349829949) =
      877654279006889313005 := by
  norm_num [sqDist]

end W32APResidues


namespace W32PairedPoles

theorem cubic_pair (u v d : ℤ) (h : u^2+u*v+v^2=3*d^2) :
    u^3-3*d^2*u=v^3-3*d^2*v := by
  have hh : u^2+u*v+v^2-3*d^2=0 := by linarith
  calc
    u^3-3*d^2*u = (v^3-3*d^2*v)+(u-v)*(u^2+u*v+v^2-3*d^2) := by ring
    _ = v^3-3*d^2*v := by rw [hh]; ring

theorem cubic_factor (x a d : ℤ) :
    (x-a)*(x^2+a*x+a^2-3*d^2) =
      x^3-3*d^2*x-(a^3-3*d^2*a) := by ring

theorem norm_flip (x y a c : ℤ) :
    (x*a-y*c)^2+(x*c+y*a)^2 =
    (x*a+y*c)^2+(-x*c+y*a)^2 := by ring

theorem real_part_flip (x y a b c : ℤ) :
    x*(a*b+c^2)-y*(c*(b-a)) -
    (x*(a*b+c^2)+y*(c*(b-a))) = -2*c*(b-a)*y := by ring

theorem entropy_gap_integer :
    (4:ℕ)^50*9^9*91^91*5^50 < 11^50*100^100 := by norm_num

theorem constant_weight_cap (m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : m*(m-1)*n/6 ≤ 2*m^2*n*(9/100)*(91/100)) :
    m ≤ 59 := by
  by_contra! hh
  have hp : 0 < (m*n)*((m-1)/6-2*m*(9/100)*(91/100)) :=
    mul_pos (mul_pos hm hn) (by linarith)
  nlinarith

theorem weighted_energy_factor (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1/4) :
    t+(11/5)*((2+t)^2/9-t) ≤ 44/45 := by
  nlinarith [mul_nonneg ht (show 0 ≤ 10-11*t by linarith)]

end W32PairedPoles


namespace W32InteractingPoles

def u1 (x : ℤ) : ℤ := 2*x^3-3356*x-27864
def v1 (x : ℤ) : ℤ := 2*x^2+403*x+3346
def u2 (x : ℤ) : ℤ := 2*x^3+4152*x-42880
def v2 (x : ℤ) : ℤ := 2*x^2+403*x-4162

def q0 (x : ℤ) : ℤ := (x+1)*(x-1)
def q1 (x : ℤ) : ℤ := (x+2)*(x-2)
def q2 (x : ℤ) : ℤ := (x+10)*(x-12)
def q3 (x : ℤ) : ℤ := (x+16)*(x-18)

theorem real_interpolation (x e f : ℤ) :
    168*(u1 x*u2 x-e*f*v1 x*v2 x) =
      (-1936032-22568*e*f)*q1 x*q2 x*q3 x +
      (1935360+22568*e*f)*q0 x*q2 x*q3 x +
      (33600+407*e*f)*q0 x*q1 x*q3 x +
      (-32256-407*e*f)*q0 x*q1 x*q2 x := by
  unfold u1 u2 v1 v2 q0 q1 q2 q3
  ring

theorem imag_interpolation (x e f : ℤ) :
    168*(e*v1 x*u2 x+f*u1 x*v2 x) =
      (232624*e-187824*f)*q1 x*q2 x*q3 x +
      (-232960*e+187488*f)*q0 x*q2 x*q3 x +
      (-4400*e+3108*f)*q0 x*q1 x*q3 x +
      (4736*e-2772*f)*q0 x*q1 x*q2 x := by
  unfold u1 u2 v1 v2 q0 q1 q2 q3
  ring

theorem anchor_phase_equalities :
    u1 (-1)*v1 1=u1 1*v1 (-1) ∧
    u1 (-2)*v1 2=u1 2*v1 (-2) ∧
    u1 (-10)*v1 12=u1 12*v1 (-10) ∧
    u1 (-16)*v1 18=u1 18*v1 (-16) ∧
    u2 (-1)*v2 1=u2 1*v2 (-1) ∧
    u2 (-2)*v2 2=u2 2*v2 (-2) ∧
    u2 (-10)*v2 12=u2 12*v2 (-10) ∧
    u2 (-16)*v2 18=u2 18*v2 (-16) := by
  norm_num [u1,v1,u2,v2]

theorem norm_switch (a b c d : ℤ) :
    (a*c-b*d)^2+(b*c+a*d)^2 =
      (a*c+b*d)^2+(b*c-a*d)^2 := by ring

theorem reflection_subtraction (x y a b r s : ℝ) :
    (x+r*a)^2+(y+r*b)^2-((x+s*a)^2+(y+s*b)^2) =
      (r-s)*(2*(x*a+y*b)+(r+s)*(a^2+b^2)) := by ring

theorem reflection_dot_lock (x y a b x' y' a' b' r s : ℝ)
    (hrs : r ≠ s) (hn : a^2+b^2=a'^2+b'^2)
    (h : (x+r*a)^2+(y+r*b)^2-((x+s*a)^2+(y+s*b)^2) =
      (x'+r*a')^2+(y'+r*b')^2-((x'+s*a')^2+(y'+s*b')^2)) :
    x*a+y*b=x'*a'+y'*b' := by
  rw [reflection_subtraction, reflection_subtraction, hn] at h
  have hh : r-s ≠ 0 := sub_ne_zero.mpr hrs
  have hp := mul_left_cancel₀ hh h
  linarith


theorem two_center_partial_fraction_numerator (x ci cj di dj : ℝ) :
    (2*(cj-ci)*x+(dj-di)-4*ci*(cj-ci))*(x^2-2*cj*x+dj) +
    (-2*(cj-ci)*x+4*cj*(cj-ci)-(dj-di))*(x^2-2*ci*x+di) =
    (dj-di)^2-4*ci*(cj-ci)*(dj-di)+4*(cj-ci)^2*di := by ring

theorem one_bridge_energy_factor (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1/4) :
    t+2*((2+t)^2/9-t) ≤ 8/9 := by
  nlinarith [mul_nonneg ht (show 0 ≤ 1-2*t by linarith)]

end W32InteractingPoles

/- Research-only elementary interfaces for private nonreal Gaussian poles. -/
namespace Fleet661ComplexPoles

theorem complexPole_norm_mul (a b c d : ℤ) :
    (a*c-b*d)^2 + (a*d+b*c)^2 =
      (a^2+b^2)*(c^2+d^2) := by ring

theorem complexPole_switch_norm (x u v : ℤ) :
    (x-u)^2+v^2 = (x-u)^2+(-v)^2 := by ring

theorem complexPole_interpolation_cross (a b c d : ℤ) :
    (a*c+b*d)*c - (b*c-a*d)*d = a*(c^2+d^2) := by ring

theorem complexPole_interpolation_cross_im (a b c d : ℤ) :
    (a*c+b*d)*d + (b*c-a*d)*c = b*(c^2+d^2) := by ring

theorem complexPole_triangle_growth_certificate :
    (20 : ℕ)*3^19 > 21*2^30 := by norm_num

theorem complexPole_cutoff_gap :
    (2 : ℚ)*(11/30-1/3)^2 = 1/450 := by norm_num

end Fleet661ComplexPoles

namespace Fleet661ComplexPoles

theorem lowHeight_nonreal_label_5017 :
    ((-61 : ℤ)^2 + (-36)^2 = 5017) ∧
    ((36 : ℤ)^2 + 61^2 = 5017) := by norm_num

theorem lowHeight_nonreal_label_1417 :
    ((11 : ℤ)^2 + 36^2 = 1417) ∧
    ((36 : ℤ)^2 + 11^2 = 1417) := by norm_num

theorem lowHeight_nonreal_polynomial_5017_distinct :
    (5 : ℤ)-44+458-756+5017 ≠ 5-54+454-1678+5017 := by norm_num

theorem lowHeight_nonreal_polynomial_1417_distinct :
    (1 : ℤ)-12+94-564+1417 ≠ 1-2+98+358+1417 := by norm_num

end Fleet661ComplexPoles

/- Research-only arithmetic interfaces for the private parallel-pole decoder. -/
namespace Fleet661ParallelPoles

theorem closePair_norm_switch (x : ℤ) :
    (-(x+2)+(x+1))^2 + (-1+(1-x))^2 = x^2 + 1 := by ring

theorem closePair_diag_one (x : ℤ) :
    (2*x+1)^2+(x+2)^2 = 5*x^2+8*x+5 := by ring

theorem closePair_diag_two (x : ℤ) :
    (2*x+3)^2+(2-x)^2 = 5*x^2+8*x+13 := by ring

theorem closePair_diag_three (x : ℤ) :
    (2*x+1)^2+(x+4)^2 = 5*x^2+12*x+17 := by ring

theorem closePair_diag_four (x : ℤ) :
    (2*x+3)^2+x^2 = 5*x^2+12*x+9 := by ring

theorem closePair_resultant (x : ℤ) :
    32 = 16*(x^2+1) - (((x+2)^2+1)-(x^2+1))*(4*x-4) := by ring

theorem triangleDifference_norm13_impossible (a b c d : ℤ)
    (ha : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2)
    (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2)
    (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hab : a = -2 ∨ a = 2 → b = 0)
    (hcd : c = -2 ∨ c = 2 → d = 0) :
    (a-c)^2+(b-d)^2 ≠ 13 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;>
    norm_num at *

theorem pairedEnergy_growth_certificate : (27 : ℚ)/15 = 9/5 := by norm_num

/-- The two opposite-color pins in a local close pair have an actual common radius. -/
theorem closePair_bilateral_pin (x : ℤ) :
    ((x+1-x)^2+(x+1-1)^2 = x^2+1) ∧
    ((x+1-(x+2))^2+(x+1-1)^2 = x^2+1) := by
  constructor <;> ring

/- Exact finite certificate from b=3,T=0,S=2. Uncompiled at this checkpoint. -/
def parallelSeedA : Finset (ℤ × ℤ) :=
  {(0,0), (18,14), (5,15), (-1,17), (-14,18), (30,16), (17,17),
   (34,18), (15,21), (-3,29), (-16,30), (1,31), (-18,34)}

def parallelSeedB : Finset (ℤ × ℤ) :=
  {(7,6), (-6,7), (11,8), (-8,11), (23,10), (28,25), (22,27),
   (9,28), (-10,23), (8,37), (-5,38), (-11,40), (-24,41)}

def parallelSeedPalette : Finset ℤ :=
  (parallelSeedA.product parallelSeedB).image
    (fun p => (p.1.1-p.2.1)^2+(p.1.2-p.2.2)^2)

theorem parallelSeedA_card : parallelSeedA.card = 13 := by decide

theorem parallelSeedB_card : parallelSeedB.card = 13 := by decide

theorem parallelSeed_disjoint : Disjoint parallelSeedA parallelSeedB := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem parallelSeed_palette_card : parallelSeedPalette.card = 56 := by decide

end Fleet661ParallelPoles

namespace W32DivisorAveragedEnergy

theorem local_nonzero_energy_identity (q : ℝ) :
    ((2*q^3+q)/3)^2-q^4-q^6/4 =
      q^2*((q^2-4)*(7*q^2+8)+36)/36 := by ring

theorem local_nonzero_energy_lower (q : ℝ) (hq : 2 ≤ q) :
    q^6/4 ≤ ((2*q^3+q)/3)^2-q^4 := by
  have hq2 : 0 ≤ q^2-4 := by
    nlinarith [mul_nonneg (show 0 ≤ q-2 by linarith) (show 0 ≤ q+2 by linarith)]
  have hpos : 0 ≤ (q^2-4)*(7*q^2+8)+36 := by
    have hm := mul_nonneg hq2 (show 0 ≤ 7*q^2+8 by positivity)
    linarith
  have h := local_nonzero_energy_identity q
  have hn : 0 ≤ q^2*((q^2-4)*(7*q^2+8)+36)/36 := by
    exact div_nonneg (mul_nonneg (sq_nonneg q) hpos) (by norm_num)
  linarith

theorem gaussian_divisor_constant : (4 : ℕ)*72^2*3 < 2^16 := by norm_num

theorem local_growth_three : (2 : ℚ)*(2+1/9)^2/9 = 722/729 := by norm_num

theorem local_growth_four : (2 : ℚ)*(2+1/16)^2/9 = 121/128 := by norm_num

theorem split_allocation_factor (a b : ℕ) : a+b+1 ≤ (a+1)*(b+1) := by
  nlinarith [Nat.zero_le (a*b)]

theorem fan_norm_difference (t : ℤ) :
    ((25*t^2+14*t-1)^2+(5*t^2-15*t-4)^2) -
    ((25*t^2+14*t-1)^2+(3*t^2-15*t-4)^2) =
      4*t^2*(t-4)*(4*t+1) := by ring

theorem fan_actual_common_pin_collision :
    ((-7 : ℤ)+462)^2+(60-44)^2 = 207281 ∧
    ((-7 : ℤ)+462)^2+(60-76)^2 = 207281 := by norm_num

theorem fan_distinct_polynomial_labels :
    (25+14-1 : ℤ)^2+(5-15-4)^2 = 1640 ∧
    (25+14-1 : ℤ)^2+(3-15-4)^2 = 1700 := by norm_num

end W32DivisorAveragedEnergy

namespace W32GroupedSliceEnergy

theorem group14_card_squared :
    (25288120 : ℕ)^2 = 639489013134400 := by norm_num

theorem group14_energy_squared :
    (124173894304147387128 : ℕ)^2 =
      15419156026657566911724105960789500088384 := by norm_num

theorem group14_growth :
    (639489013134400 : ℕ)^3 >
      2^14 * 15419156026657566911724105960789500088384 := by norm_num

theorem group11_card_squared :
    (4091495 : ℕ)^2 = 16740331335025 := by norm_num

theorem group11_energy_squared :
    (1457160604017383695 : ℕ)^2 =
      2123317025900306487012205752851853025 := by norm_num

theorem group11_growth :
    (16740331335025 : ℕ)^3 >
      2^11 * 2123317025900306487012205752851853025 := by norm_num

theorem normalized_transfer_norm (a b c d t : ℤ) :
    ((a-b)*t)^2+((c-d)*t)^2 =
      t^2*((a-b)^2+(c-d)^2) := by ring

end W32GroupedSliceEnergy

namespace W32AdjacentPairCode

theorem support_cutoff_gap : (8 : ℚ)/9-96/109 = 8/981 := by norm_num

theorem binary_entropy_certificate :
    (109 : ℕ)^218 > 2^109*12^24*97^194 := by norm_num

theorem difference_linear_constant (a b x : ℂ) :
    (x-a)*(x+1-b)-(x+1-a)*(x-b) = b-a := by ring

theorem paired_normalized_weight (a b c d t : ℤ) :
    ((a*t)*(c*t)-(b*t)*(d*t))^2+
      ((a*t)*(d*t)+(b*t)*(c*t))^2 =
        t^4*((a^2+b^2)*(c^2+d^2)) := by ring

end W32AdjacentPairCode

namespace W32EisensteinLift

def hexNorm (a b : ℤ) : ℤ := a*a-a*b+b*b

theorem norm_mul (a b c d : ℤ) :
    hexNorm (a*c-b*d) (a*d+b*c-b*d) =
      hexNorm a b * hexNorm c d := by
  unfold hexNorm
  ring

theorem norm_conjugate (a b : ℤ) :
    hexNorm (a-b) (-b) = hexNorm a b := by
  unfold hexNorm
  ring

theorem norm_double (a b : ℤ) :
    hexNorm (2*a) (2*b) = 4 * hexNorm a b := by
  unfold hexNorm
  ring

theorem norm_positive_identity (a b : ℤ) :
    4 * hexNorm a b = (2*a-b)^2 + 3*b^2 := by
  unfold hexNorm
  ring

theorem palette_b2 : (19^2-3^2)/8 - 2*2 + 2 - 16*(2*1/2) = (26 : ℕ) := by decide
theorem palette_b3 : (19^3-3^3)/8 - 2*3 + 2 - 16*(3*2/2) = (802 : ℕ) := by decide
theorem palette_b4 : (19^4-3^4)/8 - 2*4 + 2 - 16*(4*3/2) = (16178 : ℕ) := by decide

end W32EisensteinLift

namespace Fleet661EisensteinGrouped

def normForm (a b : ℤ) : ℤ := a*a - a*b + b*b

theorem norm_mul (a b c d : ℤ) :
    normForm (a*c-b*d) (a*d+b*c-b*d) =
      normForm a b * normForm c d := by
  unfold normForm
  ring

theorem norm_add (a b c d : ℤ) :
    normForm (a+c) (b+d) =
      normForm a b + normForm c d + (2*a*c-a*d-b*c+2*b*d) := by
  unfold normForm
  ring

theorem norm_conj (a b : ℤ) :
    normForm (a-b) (-b) = normForm a b := by
  unfold normForm
  ring

theorem norm_mod_two_zero (a b : ZMod 2) :
    a*a - a*b + b*b = 0 ↔ a = 0 ∧ b = 0 := by
  have cases2 (x : ZMod 2) : x = 0 ∨ x = 1 := by
    have hx := ZMod.val_lt x
    have hv : x.val = 0 ∨ x.val = 1 := by omega
    rcases hv with h0 | h1
    · left
      calc x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
           _ = 0 := by simp [h0]
    · right
      calc x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
           _ = 1 := by simp [h1]
  rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp

theorem inner_seed_norms :
    normForm 10 1 = 91 ∧ normForm 9 (-1) = 91 := by
  norm_num [normForm]

theorem grouped_winner_norms :
    normForm (-163) 102 = 53599 ∧
    normForm (-122) 145 = 53599 ∧
    normForm (-267) (-145) = 53599 ∧
    normForm (-265) (-102) = 53599 := by
  norm_num [normForm]

theorem energy_arithmetic (m : ℚ) :
    m^2 + m*(m-1) + 4*(m*(m-1)*(m-2)/6) = (2*m^3+m)/3 := by
  ring

theorem fingerprint_norm_roots (a b c d : ℤ)
    (hs : a+b=c+d) (hp : a*b=c*d) :
    (a-c)*(a-d)=0 := by
  calc
    (a-c)*(a-d) = a*a-a*(c+d)+c*d := by ring
    _ = a*a-a*(a+b)+a*b := by rw [← hs, ← hp]
    _ = 0 := by ring

end Fleet661EisensteinGrouped

namespace W32GeometricEisenstein

theorem entropy_gap_certificate : (7 : ℕ)^42 > 2^109 := by norm_num

theorem entropy_tenth_certificate : (7 : ℕ)^420 > 2^1139 := by
  calc
    (7 : ℕ)^420 = (7^7)^60 := by rw [← pow_mul]
    _ > (2^19)^60 := by (gcongr; norm_num)
    _ = 2^1140 := by rw [← pow_mul]
    _ = 2^1139 * 2 := by rw [← pow_succ]
    _ > 2^1139 := by
      have h : 0 < (2 : ℕ)^1139 := pow_pos (by decide) _
      omega

theorem local_representation_mass : 7 + 6*4 + 6*2 + 6 = (49 : ℕ) := by decide

theorem local_norm_mean : (6*4 + 6*2*3 + 6*4 : ℚ)/49 = 12/7 := by norm_num

def hn (p : ℤ × ℤ) : ℤ := p.1*p.1-p.1*p.2+p.2*p.2

def ha (p q : ℤ × ℤ) : ℤ × ℤ := (p.1+q.1,p.2+q.2)

def hs (p q : ℤ × ℤ) : ℤ × ℤ := (p.1-q.1,p.2-q.2)

def hm (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1-p.2*q.2)

theorem norm_mul (p q : ℤ × ℤ) : hn (hm p q) = hn p * hn q := by
  unfold hn hm
  ring

def seedHex : Finset (ℤ × ℤ) :=
  {(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)}

def seedCloud : Finset (ℤ × ℤ) :=
  (seedHex ×ˢ seedHex).image fun p => ha (hm (3,-2) p.1) (hm (5,2) p.2)

def seedA : Finset (ℤ × ℤ) :=
  (seedCloud.filter fun p => p.1 % 2 = 0).erase (0,0)

def seedB : Finset (ℤ × ℤ) :=
  seedCloud.filter fun p => p.1 % 2 = 1

def seedPalette : Finset ℤ :=
  (seedA ×ˢ seedB).image fun p => hn (hs p.1 p.2)

set_option maxRecDepth 12000 in
theorem seedA_card : seedA.card = 24 := by decide

set_option maxRecDepth 12000 in
theorem seedB_card : seedB.card = 24 := by decide

set_option maxRecDepth 12000 in
theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem seed_palette_card : seedPalette.card = 25 := by decide

end W32GeometricEisenstein

namespace W32CarryHeat

variable {R : Type*} [CommRing R]

def carryDigits (g h p : R) : List R → List R
  | [] => []
  | c :: cs => (h*p-g*c) :: carryDigits g h c cs

def lastCarry (p : R) : List R → R
  | [] => p
  | c :: cs => lastCarry c cs

def geometricEval (g h : R) : List R → R
  | [] => 0
  | d :: ds => h^ds.length*d + g*geometricEval g h ds

theorem carryDigits_length (g h p : R) (cs : List R) :
    (carryDigits g h p cs).length = cs.length := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp [carryDigits, ih]

theorem carry_telescoping (g h p : R) (cs : List R) :
    geometricEval g h (carryDigits g h p cs) =
      h^cs.length*p-g^cs.length*lastCarry p cs := by
  induction cs generalizing p with
  | nil => simp [geometricEval, carryDigits, lastCarry]
  | cons c cs ih =>
      simp only [carryDigits, geometricEval, carryDigits_length,
        lastCarry, List.length_cons, pow_succ]
      rw [ih c]
      ring

theorem carry_telescoping_zero (g h : R) (cs : List R)
    (hc : lastCarry (0 : R) cs = 0) :
    geometricEval g h (carryDigits g h 0 cs) = 0 := by
  rw [carry_telescoping, hc]
  ring

def residueDigits13 : List ℕ := [0,1,12,3,10,4,9]

def residueFour13 : List ℕ :=
  residueDigits13.flatMap fun a =>
    residueDigits13.flatMap fun b =>
      residueDigits13.flatMap fun c =>
        residueDigits13.map fun d => (a+13-b+13-c+d)%13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem residueFour13_counts :
    (List.range 13).map (fun r => residueFour13.count r) =
      [199,187,180,187,187,180,180,180,180,187,187,180,187] := by decide

theorem carry_probability_gap : (199 : ℚ)/2401 < 1/7 := by norm_num

theorem low_radix_norms :
    (3 : ℤ)^2-3*1+1^2 = 7 ∧ (4 : ℤ)^2-4*1+1^2 = 13 := by norm_num

end W32CarryHeat

namespace W32VariableCarry

/-- Every choice of the final three signed digits determines exactly one first digit. -/
def signedFiberEquiv {G : Type*} [AddCommGroup G] (r : G) :
    {t : G × G × G × G // t.1 - t.2.1 - t.2.2.1 + t.2.2.2 = r} ≃ G × G × G where
  toFun t := t.1.2
  invFun t := ⟨(r + t.1 + t.2.1 - t.2.2, t), by
    change r + t.1 + t.2.1 - t.2.2 - t.1 - t.2.1 + t.2.2 = r
    abel⟩
  left_inv := by
    rintro ⟨⟨a,b,c,d⟩,h⟩
    apply Subtype.ext
    change (r + b + c - d,b,c,d) = (a,b,c,d)
    have ha : r + b + c - d = a := by
      rw [← h]
      abel
    rw [ha]
  right_inv := by intro t; rfl

theorem signedFiberCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r : G) :
    Fintype.card {t : G × G × G × G // t.1 - t.2.1 - t.2.2.1 + t.2.2.2 = r} =
      Fintype.card G ^ 3 := by
  simpa [Fintype.card_prod, pow_succ, mul_assoc] using
    Fintype.card_congr (signedFiberEquiv r)

theorem signedSquare (a b c d : ℝ) :
    (a-b-c+d)^2 = a^2+b^2+c^2+d^2 - 2*a*b - 2*a*c + 2*a*d +
      2*b*c - 2*b*d - 2*c*d := by ring

theorem signedCubicSwap (a b c d : ℝ) :
    (a-b-c+d)^3 + (b-a-d+c)^3 = 0 := by ring

theorem carryTelescopingStep (x y g h w v : ℂ) (hw : w*g = v*h) :
    w * (h*x-g*y) + v*h*y = w*h*x := by
  calc
    w * (h*x-g*y) + v*h*y = w*h*x - (w*g)*y + (v*h)*y := by ring
    _ = w*h*x := by rw [hw]; ring

end W32VariableCarry

namespace W32OrbitMatching

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

theorem rotationNorm (a b : ℤ) : en (a-b) a = en a b := by
  unfold en
  ring

theorem orthogonalDecomposition (a c : ℤ) :
    en (a+c) (2*c) = en a 0 + en c (2*c) := by
  unfold en
  ring

theorem orthogonalSignSwap (a c : ℤ) :
    en (a+c) (2*c) = en (a-c) (-2*c) := by
  unfold en
  ring

theorem adjacentEdgeNorm (a b : ℤ) :
    en (a-(a-b)) (b-a) = en a b := by
  unfold en
  ring

theorem antipodalAdjacentCross (a b c : Bool) :
    a ≠ b ∨ b ≠ c ∨ c ≠ !a := by
  cases a <;> cases b <;> cases c <;> decide

theorem orbitHallRounding (a b : ℕ) (h : 6*a ≤ 6*b+1) :
    a ≤ b := by omega

theorem innerDiskUnique (r s d p : ℝ)
    (h : r+s < p) (hd : d ≤ r+s) (hp : p ≤ d) : False := by linarith

end W32OrbitMatching

namespace W32ColorEquations

theorem eisensteinNormSwap (a b : ℤ) :
    a*a-a*b+b*b = (a-b)*(a-b)-(a-b)*(-b)+(-b)*(-b) := by ring

theorem pathColorChange {α : Type*} (c : α → Bool) (x y z : α)
    (h : c x ≠ c z) : c x ≠ c y ∨ c y ≠ c z := by
  by_cases hxy : c x = c y
  · right
    intro hyz
    exact h (hxy.trans hyz)
  · exact Or.inl hxy

theorem coreContainsBoth (a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (h : n < a+b) : 0 < a ∧ 0 < b := by omega

theorem coreRadiusBudget (r t s x e : ℝ) (h : t+2*s < r)
    (hx : x ≤ t) (he : e ≤ 2*s) : x+e < r := by linarith

theorem componentTooLarge (a b n : ℕ) (h : a+b = 2*n)
    (hc : n < a) : b < n := by omega

def seedA : Finset (ℤ × ℤ) := {(4, 2), (2, 4), (-2, 2), (-4, -1), (-3, -4), (1, -3), (4, 1), (3, 4), (-1, 3), (-3, -3), (0, -3), (3, 0), (3, 3), (0, 3), (-3, 0), (-3, -2), (-1, -3), (2, -1), (3, 2), (1, 3), (-2, 1), (-3, -1), (-2, -3), (1, -2), (3, 1), (2, 3), (-1, 2), (-2, -2), (0, -2), (2, 0), (2, 2), (0, 2), (-2, 0), (-2, -1), (-1, -2), (1, -1), (2, 1), (1, 2), (-1, 1), (-1, -1), (0, -1), (1, 0), (1, 1), (0, 1), (-1, 0)}

def seedB : Finset (ℤ × ℤ) := {(-5, -5), (0, -5), (5, 0), (5, 5), (0, 5), (-5, 0), (-5, -4), (-1, -5), (4, -1), (5, 4), (1, 5), (-4, 1), (-5, -3), (-2, -5), (3, -2), (5, 3), (2, 5), (-3, 2), (-5, -2), (-3, -5), (2, -3), (5, 2), (3, 5), (-2, 3), (-5, -1), (-4, -5), (1, -4), (5, 1), (4, 5), (-1, 4), (-4, -4), (0, -4), (4, 0), (4, 4), (0, 4), (-4, 0), (-4, -3), (-1, -4), (3, -1), (4, 3), (1, 4), (-3, 1), (-4, -2), (-2, -4), (2, -2)}

def seedPalette : Finset ℤ :=
    (seedA ×ˢ seedB).image fun p =>
      (p.1.1-p.2.1)^2-(p.1.1-p.2.1)*(p.1.2-p.2.2)+(p.1.2-p.2.2)^2

theorem seedA_card : seedA.card = 45 := by decide

theorem seedB_card : seedB.card = 45 := by decide

theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem seed_palette_card : seedPalette.card = 27 := by decide

end W32ColorEquations


namespace W32CoreSeparators

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

theorem norm_mul (a b c d : ℤ) :
    en (a*c-b*d) (a*d+b*c-b*d) = en a b * en c d := by
  unfold en
  ring

theorem norm_conj (a b : ℤ) : en (a-b) (-b) = en a b := by
  unfold en
  ring

theorem equal_norm_rotation (a b c d x y : ℤ) (h : en a b = en c d) :
    en (a*x-b*y) (a*y+b*x-b*y) = en (c*x-d*y) (c*y+d*x-d*y) := by
  simp only [norm_mul, h]

theorem shell_width (s r : ℝ) (hs : r ≤ s) (hr : 0 < r) :
    (s+r/4)^2-(s-r/4)^2 ≥ r^2 := by
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hs)]

theorem scaled_label_injective (D x y : ℤ) (hD : D ≠ 0)
    (h : D^2*x = D^2*y) : x = y := by
  exact mul_left_cancel₀ (pow_ne_zero 2 hD) h

def seedA : Finset (ℤ × ℤ) := {(-7, -4), (-7, -3), (-6, -5), (-6, -4), (-6, -3), (-6, -2), (-6, -1), (-5, -6), (-5, -5), (-5, -4), (-5, -3), (-5, -2), (-5, -1), (-5, 0), (-5, 1), (-4, -7), (-4, -6), (-4, -5), (-4, -4), (-4, -3), (-4, -2), (-4, -1), (-4, 1), (-4, 2), (-4, 3), (-3, -7), (-3, -6), (-3, 3), (-3, 4), (-2, -6), (-2, 4), (-1, -6), (-1, -5), (-1, 4), (-1, 5), (0, -5), (0, 5), (1, -5), (1, -4), (1, 5), (1, 6), (2, -4), (2, 6), (3, -4), (3, -3), (3, 6), (3, 7), (4, -3), (4, -2), (4, -1), (4, 5), (4, 6), (4, 7), (5, -1), (5, 0), (5, 1), (5, 4), (5, 5), (5, 6), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (7, 3), (7, 4)}
def seedB : Finset (ℤ × ℤ) := {(-4, 0), (-3, -5), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-2, -5), (-2, -4), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-2, 3), (-1, -4), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -4), (0, -3), (0, -2), (0, -1), (0, 1), (0, 2), (0, 3), (0, 4), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, -3), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3)}
def seedPalette : Finset ℤ :=
    (seedA ×ˢ seedB).image fun p =>
      en (p.1.1-p.2.1) (p.1.2-p.2.2)

theorem seedA_card : seedA.card = 66 := by decide
theorem seedB_card : seedB.card = 66 := by decide
theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem seed_palette_card : seedPalette.card = 37 := by decide

end W32CoreSeparators


namespace W32SparseCore

open scoped BigOperators

theorem wedge_sum_comm {α β γ : Type*} (A : Finset α) (B : Finset β)
    (H : Finset γ) (u : α → γ → ℤ) (v : β → γ → ℤ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ h ∈ H, u a h * v b h) =
      ∑ h ∈ H, (∑ a ∈ A, u a h) * (∑ b ∈ B, v b h) := by
  calc
    _ = ∑ a ∈ A, ∑ h ∈ H, ∑ b ∈ B, u a h * v b h := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ h ∈ H, ∑ a ∈ A, ∑ b ∈ B, u a h * v b h :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]

theorem degree_budget (a b d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a + b ≤ d) : 4 * a * b ≤ d^2 := by
  have hs : 0 ≤ d + a + b := by linarith
  nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr hd) hs]

theorem sum_degree_budget {α : Type*} (H : Finset α) (a b d : α → ℤ)
    (ha : ∀ h ∈ H, 0 ≤ a h) (hb : ∀ h ∈ H, 0 ≤ b h)
    (hd : ∀ h ∈ H, a h + b h ≤ d h) :
    (∑ h ∈ H, 4 * a h * b h) ≤ ∑ h ∈ H, (d h)^2 := by
  exact Finset.sum_le_sum fun h hh => degree_budget _ _ _ (ha h hh) (hb h hh) (hd h hh)

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

def seedA : Finset (ℤ × ℤ) := {(-7, -5), (-7, -2), (-6, -6), (-6, -3), (-6, 0), (-5, -7), (-5, -4), (-5, -1), (-5, 2), (-4, -5), (-4, -2), (-4, 1), (-3, -6), (-3, -3), (-3, 0), (-3, 3), (-2, -7), (-2, -4), (-2, -1), (-2, 2), (-2, 5), (-1, -5), (-1, -2), (-1, 1), (-1, 4), (0, -6), (0, -3), (0, 3), (0, 6), (1, -4), (1, -1), (1, 2), (1, 5), (2, -5), (2, -2), (2, 1), (2, 4), (2, 7), (3, -3), (3, 0), (3, 3), (3, 6), (4, -1), (4, 2), (4, 5), (5, -2), (5, 1), (5, 4), (5, 7), (6, 0), (6, 3), (6, 6), (7, 2), (7, 5)}
def seedB : Finset (ℤ × ℤ) := {(-5, -5), (-5, -3), (-5, -2), (-5, 0), (-4, -4), (-4, -3), (-4, -1), (-4, 0), (-3, -5), (-3, -4), (-3, -2), (-3, -1), (-3, 1), (-3, 2), (-2, -5), (-2, -3), (-2, -2), (-2, 0), (-2, 1), (-2, 3), (-1, -4), (-1, -3), (-1, 2), (-1, 3), (0, -5), (0, -4), (0, -2), (0, 2), (0, 4), (0, 5), (1, -3), (1, -2), (1, 3), (1, 4), (2, -3), (2, -1), (2, 0), (2, 2), (2, 3), (2, 5), (3, -2), (3, -1), (3, 1), (3, 2), (3, 4), (3, 5), (4, 0), (4, 1), (4, 3), (4, 4), (5, 0), (5, 2), (5, 3), (5, 5)}
def seedPalette : Finset ℤ :=
    (seedA ×ˢ seedB).image fun p => en (p.1.1-p.2.1) (p.1.2-p.2.2)

theorem seedA_card : seedA.card = 54 := by decide
theorem seedB_card : seedB.card = 54 := by decide
theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem seed_palette_card : seedPalette.card = 27 := by decide

theorem seed_no_unit_ring :
    ((seedA ∪ seedB).filter fun p => en p.1 p.2 ≤ 1) = ∅ := by decide

end W32SparseCore

namespace W32SparseResidue

def commonNeighbors {α : Type*} (W : Finset α) (R : α → α → Prop)
    [DecidableRel R] (a u : α) : Finset α :=
  W.filter fun v => R a v ∧ R u v

def anchorCandidates {α : Type*} [DecidableEq α] (W : Finset α)
    (R : α → α → Prop) [DecidableRel R] (n : ℕ) (a b : α) : Finset α :=
  W.filter fun u => R u b ∧ (u = a ∨ n ≤ (commonNeighbors W R a u).card)

theorem common_card_of_biclique {α : Type*} (W A B : Finset α)
    (R : α → α → Prop) [DecidableRel R] (hB : B ⊆ W)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) {a u : α} (ha : a ∈ A) (hu : u ∈ A) :
    B.card ≤ (commonNeighbors W R a u).card := by
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.mpr ⟨hB hv, hAB a ha v hv, hAB u hu v hv⟩

theorem anchor_subset_of_biclique {α : Type*} [DecidableEq α]
    (W A B : Finset α) (R : α → α → Prop) [DecidableRel R] (n : ℕ)
    (hA : A ⊆ W) (hB : B ⊆ W)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) (hn : n ≤ B.card)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    A ⊆ anchorCandidates W R n a b := by
  intro u hu
  exact Finset.mem_filter.mpr ⟨hA hu, hAB u hu b hb,
    Or.inr (hn.trans (common_card_of_biclique W A B R hB hAB ha hu))⟩

theorem anchor_card_of_biclique {α : Type*} [DecidableEq α]
    (W A B : Finset α) (R : α → α → Prop) [DecidableRel R] (n : ℕ)
    (hA : A ⊆ W) (hB : B ⊆ W)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) (hn : n ≤ B.card)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    A.card ≤ (anchorCandidates W R n a b).card :=
  Finset.card_le_card (anchor_subset_of_biclique W A B R n hA hB hAB hn ha hb)

theorem rectangle_witness {α : Type*} [DecidableEq α]
    (W A B : Finset α) (R : α → α → Prop) [DecidableRel R] (n : ℕ)
    (hA : A ⊆ W) (hB : B ⊆ W) (hSymm : ∀ ⦃u v⦄, R u v → R v u)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) (hnA : n ≤ A.card) (hnB : n ≤ B.card)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) (bad : α → α → Prop)
    (hw : ∃ u ∈ A, ∃ v ∈ B, ¬ bad u v) :
    ∃ u ∈ anchorCandidates W R n a b,
      ∃ v ∈ anchorCandidates W R n b a, R u v ∧ ¬ bad u v := by
  obtain ⟨u, hu, v, hv, hbad⟩ := hw
  have hBA : ∀ v ∈ B, ∀ u ∈ A, R v u :=
    fun v hv u hu => hSymm (hAB u hu v hv)
  exact ⟨u, anchor_subset_of_biclique W A B R n hA hB hAB hnB ha hb hu,
    v, anchor_subset_of_biclique W B A R n hB hA hBA hnA hb ha hv,
    hAB u hu v hv, hbad⟩

theorem double_slot_no_common {ι α : Type*}
    (A B : Finset (ι → α)) (b₀ : ι → α) (w : ι → ι → α)
    (hb₀ : b₀ ∈ B) (hw : ∀ s, w s ∈ B)
    (hvar : ∀ s, w s s ≠ b₀ s)
    (hcover : ∀ a ∈ A, ∀ b ∈ B, ∃ s, a s = b s) :
    ∀ a ∈ A, ∃ s t, s ≠ t ∧ a s = b₀ s ∧ a t = w s t := by
  intro a ha
  obtain ⟨s, hs⟩ := hcover a ha b₀ hb₀
  obtain ⟨t, ht⟩ := hcover a ha (w s) (hw s)
  refine ⟨s, t, ?_, hs, ht⟩
  intro he
  subst t
  exact hvar s (ht.symm.trans hs)

theorem double_slot_common {ι α : Type*}
    (A B : Finset (ι → α)) (a₀ : ι → α) (s : ι) (v : α)
    (ha₀ : a₀ ∈ A) (ha : a₀ s ≠ v) (hcommon : ∀ b ∈ B, b s = v)
    (hcover : ∀ a ∈ A, ∀ b ∈ B, ∃ t, a t = b t) :
    ∀ b ∈ B, ∃ t, s ≠ t ∧ b s = v ∧ a₀ t = b t := by
  intro b hb
  obtain ⟨t, ht⟩ := hcover a₀ ha₀ b hb
  refine ⟨t, ?_, hcommon b hb, ht⟩
  intro he
  subst t
  exact ha (ht.trans (hcommon b hb))

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

def seedA : Finset (ℤ × ℤ) := {(6,20), (6,-11), (2,21), (2,-10)}
def seedB : Finset (ℤ × ℤ) := {(-3,3), (11,7), (-7,4), (15,6)}
def seedPalette : Finset ℤ :=
  (seedA ×ˢ seedB).image fun p => en (p.1.1-p.2.1) (p.1.2-p.2.2)

theorem seedA_card : seedA.card = 4 := by decide
theorem seedB_card : seedB.card = 4 := by decide
theorem seed_disjoint : Disjoint seedA seedB := by decide
theorem seed_palette_exact : seedPalette = {217,259,403,589} := by decide

end W32SparseResidue


namespace W32StripMasks

theorem strip_zero_same_orientation {F : Type*} [Field F]
    (S T : Set F) {u v u' v' : F}
    (ha : (u ∈ S ∧ v ∉ T) ∨ (u ∉ S ∧ v ∈ T))
    (hb : (u' ∈ S ∧ v' ∉ T) ∨ (u' ∉ S ∧ v' ∈ T))
    (h : (u-u') * (v-v') = 0) :
    ((u ∈ S ∧ u' ∈ S) ∨ (u ∉ S ∧ u' ∉ S)) ∧
      (u = u' ∨ v = v') := by
  have he : u = u' ∨ v = v' := by
    rcases mul_eq_zero.mp h with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (sub_eq_zero.mp h₂)
  refine ⟨?_, he⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl ⟨ha.1, hb.1⟩
  · rcases he with h₁ | h₂
    · subst u'
      exact (hb.1 ha.1).elim
    · subst v'
      exact (ha.2 hb.2).elim
  · rcases he with h₁ | h₂
    · subst u'
      exact (ha.1 hb.1).elim
    · subst v'
      exact (hb.2 ha.2).elim
  · exact Or.inr ⟨ha.1, hb.1⟩

theorem nonzero_pin_snd_unique {F : Type*} [Field F]
    {u v x y₁ y₂ L : F} (hL : L ≠ 0)
    (h₁ : (u-x)*(v-y₁) = L) (h₂ : (u-x)*(v-y₂) = L) :
    y₁ = y₂ := by
  have hne : u-x ≠ 0 := by
    intro hx
    apply hL
    calc
      L = (u-x)*(v-y₁) := h₁.symm
      _ = 0 := by rw [hx, zero_mul]
  have hz : (u-x)*((v-y₁)-(v-y₂)) = 0 := by
    rw [mul_sub, h₁, h₂, sub_self]
  rcases mul_eq_zero.mp hz with hz | hz
  · exact (hne hz).elim
  · calc
      y₁ = v-(v-y₁) := by ring
      _ = v-(v-y₂) := by rw [sub_eq_zero.mp hz]
      _ = y₂ := by ring

theorem nonzero_pin_fst_injective {F : Type*} [Field F]
    {u v L : F} (hL : L ≠ 0) :
    Function.Injective
      (fun z : {z : F × F // (u-z.1)*(v-z.2) = L} => z.val.1) := by
  intro a b hab
  apply Subtype.ext
  have h₂ : (u-a.val.1)*(v-b.val.2) = L := by
    simpa only [hab] using b.property
  exact Prod.ext hab (nonzero_pin_snd_unique hL a.property h₂)

theorem nonzero_pin_snd_injective {F : Type*} [Field F]
    {u v L : F} (hL : L ≠ 0) :
    Function.Injective
      (fun z : {z : F × F // (u-z.1)*(v-z.2) = L} => z.val.2) := by
  intro a b hab
  apply Subtype.ext
  have h₁ : (v-a.val.2)*(u-a.val.1) = L := by
    rw [mul_comm]
    exact a.property
  have h₂ : (v-a.val.2)*(u-b.val.1) = L := by
    change a.val.2 = b.val.2 at hab
    rw [hab, mul_comm]
    exact b.property
  exact Prod.ext (nonzero_pin_snd_unique hL h₁ h₂) hab

theorem strip_overlap_algebra (p q a c : ℤ) :
    a*(p-2*q+c)+c*(p-2*q+a)+2*(q-a)*(q-c) =
      2*q^2+(p-4*q)*(a+c)+4*a*c := by
  ring

theorem strip_degree (p q : ℕ) (hq : q ≤ p) :
    (p-q)+q-1 = p-1 := by
  omega

theorem strip_row_weight (p q t : ℤ) :
    (p-1)*t+(2*q*(p-q)-(p-1)) =
      2*q*(p-q)+(t-1)*(p-1) := by
  ring

theorem exclusive_probability_lower {a c : ℝ}
    (ha : a ≤ 1/2) (hc : 0 ≤ c) :
    a ≤ a*(1-c)+(1-a)*c := by
  have h : 0 ≤ c*(1-2*a) := mul_nonneg hc (by linarith)
  nlinarith

end W32StripMasks


namespace W32StripBisectors

theorem opposite_corner_left {F : Type*} [Field F]
    (u₁ v₁ u₂ v₂ : F) :
    (u₁-u₁)*(v₂-v₁) = (u₁-u₂)*(v₂-v₂) := by
  simp

theorem opposite_corner_right {F : Type*} [Field F]
    (u₁ v₁ u₂ v₂ : F) :
    (u₂-u₁)*(v₁-v₁) = (u₂-u₂)*(v₁-v₂) := by
  simp

theorem bisector_at_left_coordinate {F : Type*} [Field F]
    {u₁ v₁ u₂ v₂ y : F} (hu : u₁ ≠ u₂)
    (h : (u₁-u₁)*(y-v₁) = (u₁-u₂)*(y-v₂)) : y = v₂ := by
  have hh : (u₁-u₂)*(y-v₂) = 0 := by
    simpa only [sub_self, zero_mul] using h.symm
  rcases mul_eq_zero.mp hh with hz | hz
  · exact (hu (sub_eq_zero.mp hz)).elim
  · exact sub_eq_zero.mp hz

theorem bisector_at_right_coordinate {F : Type*} [Field F]
    {u₁ v₁ u₂ v₂ x : F} (hv : v₂ ≠ v₁)
    (h : (x-u₁)*(v₂-v₁) = (x-u₂)*(v₂-v₂)) : x = u₁ := by
  have hh : (x-u₁)*(v₂-v₁) = 0 := by
    simpa only [sub_self, mul_zero] using h
  rcases mul_eq_zero.mp hh with hz | hz
  · exact sub_eq_zero.mp hz
  · exact (hv (sub_eq_zero.mp hz)).elim

theorem singleton_opposite_no_collision {F : Type*} [Field F]
    {s t bv cu x y : F} (hbv : bv ≠ t) (hcu : cu ≠ s)
    (ha : (x=s ∧ y≠t) ∨ (x≠s ∧ y=t)) :
    (x-s)*(y-bv) ≠ (x-cu)*(y-t) := by
  intro h
  rcases ha with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx] at h
    have hz : (s-cu)*(y-t) = 0 := by
      simpa only [sub_self, zero_mul] using h.symm
    exact (mul_ne_zero (sub_ne_zero.mpr hcu.symm) (sub_ne_zero.mpr hy)) hz
  · rw [hy] at h
    have hz : (x-s)*(t-bv) = 0 := by
      simpa only [sub_self, mul_zero] using h
    exact (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hbv.symm)) hz

theorem singleton_equal_labels_same_orientation {F : Type*} [Field F]
    {s t x y u₁ v₁ u₂ v₂ : F}
    (ha : (x=s ∧ y≠t) ∨ (x≠s ∧ y=t))
    (hb : (u₁=s ∧ v₁≠t) ∨ (u₁≠s ∧ v₁=t))
    (hc : (u₂=s ∧ v₂≠t) ∨ (u₂≠s ∧ v₂=t))
    (h : (x-u₁)*(y-v₁) = (x-u₂)*(y-v₂)) :
    (u₁=s ↔ u₂=s) := by
  rcases hb with ⟨hb₁,hb₂⟩ | ⟨hb₁,hb₂⟩ <;>
    rcases hc with ⟨hc₁,hc₂⟩ | ⟨hc₁,hc₂⟩
  · simp [hb₁,hc₁]
  · rw [hb₁,hc₂] at h
    exact (singleton_opposite_no_collision hb₂ hc₁ ha h).elim
  · rw [hb₂,hc₁] at h
    exact (singleton_opposite_no_collision hc₂ hb₁ ha h.symm).elim
  · simp [hb₁,hc₁]

theorem eisenstein_perp_norm (x y : ℤ) :
    (2*y-x)^2 - (2*y-x)*(-(2*x-y)) + (-(2*x-y))^2 =
    3*(x^2-x*y+y^2) := by
  ring

theorem eisenstein_bisector_linearization (x y bx bY cx cy : ℤ) :
    (x-bx)^2-(x-bx)*(y-bY)+(y-bY)^2 -
      ((x-cx)^2-(x-cx)*(y-cy)+(y-cy)^2) =
      (bx^2-bx*bY+bY^2)-(cx^2-cx*cy+cy^2) -
      ((2*(bx-cx)-(bY-cy))*x+(2*(bY-cy)-(bx-cx))*y) := by
  ring

def seedA : Finset (ℤ × ℤ) :=
  {(-14,-9),(-10,-17),(11,5),(-9,-12),(5,15),(-10,-16),(7,5),(-15,0),(-17,4),(16,8),(-16,-6),(-5,-1)}

def seedB : Finset (ℤ × ℤ) :=
  {(-14,-14),(10,-5),(-2,16),(25,4),(-2,-12),(-23,-13),(23,15),(-1,-21),(-24,-9),(-4,20),(5,-20),(-8,4)}

def seedSquared (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem seed_certificate :
    seedA.card = 12 ∧ seedB.card = 12 ∧ Disjoint seedA seedB ∧
      ((seedA.product seedB).image (fun z => seedSquared z.1 z.2)).card = 85 := by
  decide

end W32StripBisectors


namespace W32WideStrips

theorem transfer_square (a b : ℤ) (h : b + 2 ≤ a) :
    (a-1)^2+(b+1)^2 < a^2+b^2 := by
  nlinarith

theorem transfer_choose_twice (a b : ℤ) (h : b + 2 ≤ a) :
    (a-1)*(a-2)+(b+1)*b < a*(a-1)+b*(b-1) := by
  nlinarith

theorem transfer_product (a b : ℤ) (h : b + 2 ≤ a) :
    a*b < (a-1)*(b+1) := by
  nlinarith

theorem uniform_sieve_cap (k W L q : ℝ)
    (hk : 0 ≤ k) (hW : 0 < W) (_hq : 0 < q)
    (hm : 4*q*L ≤ W)
    (hs : k * (W - 2*q*L) ≤ 2*q*W) :
    k ≤ 4*q := by
  by_contra! h
  have h₁ : 0 ≤ k * (W - 4*q*L) :=
    mul_nonneg hk (sub_nonneg.mpr hm)
  have h₂ : 0 < (k - 4*q)*W :=
    mul_pos (sub_pos.mpr h) hW
  nlinarith

theorem energy_lower (m n q K : ℝ)
    (_hm : 0 < m) (hn : 1 ≤ n) (hq : 0 ≤ q)
    (hmn : m ≤ n) (hK : 0 ≤ K)
    (h : m*n ≤ K*(m+4*q*(n-1))) :
    m ≤ K*(1+4*q) := by
  have h₁ : m+4*q*(n-1) ≤ n*(1+4*q) := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hK
  have hp : 0 < n := by linarith
  by_contra! hc
  have h₃ := mul_lt_mul_of_pos_right hc hp
  nlinarith

def witnessA : Finset (ℤ × ℤ) := {(0,0),(1,0)}
def witnessB : Finset (ℤ × ℤ) := {(0,1),(-1,-1)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

theorem witness_palette :
    witnessA.card = 2 ∧ witnessB.card = 2 ∧ Disjoint witnessA witnessB ∧
    (witnessA.product witnessB).image (fun z => sq z.1 z.2) = {1,3} := by
  decide

theorem witness_integer_cap : (7*13*19*31*37 : ℕ) > 70*35*35 := by decide

end W32WideStrips

namespace W32TightSieveWitness

def A : Finset (ℤ × ℤ) := {(-24,-30),(0,0),(1,0)}
def B : Finset (ℤ × ℤ) := {(-1,-1),(0,1),(39,27)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

theorem exact_palette :
    A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
    (A.product B).image (fun z => sq z.1 z.2) =
      {1,3,703,793,1147,1197,3627} := by decide

theorem strict_vandermonde : (7*13*19*31*37 : ℕ) > 69*34*35 := by decide

theorem tight_radius : (69 : ℕ)^2 ≤ 4*1197 ∧ 4*1197 < 70^2 := by decide

end W32TightSieveWitness

namespace W32PinnedCircle

theorem bucket_balance_identity (r s e : ℤ) :
    r*(r*s*(s-1)+2*e*s) - ((r*s+e)^2-r*(r*s+e)) =
      e*(r-e) := by ring

theorem two_line_lower (a b : ℝ) :
    (a+b)^2/4-(a+b)/2 ≤ (a*(a-1)+b*(b-1))/2 := by
  nlinarith [sq_nonneg (a-b)]

theorem mass_cap (k S L q : ℝ)
    (hk : 0 ≤ k) (hS : 0 < S) (hL : 0 ≤ L) (hq : 0 < q)
    (hMass : 4*q*L ≤ S)
    (hBudget : k*(S-2*q*L) ≤ 2*q*(S-L)) :
    k ≤ 4*q := by
  have hqL : 0 ≤ q*L := mul_nonneg hq.le hL
  by_contra! hbad
  have h₁ : 0 ≤ k*(S-4*q*L) := mul_nonneg hk (sub_nonneg.mpr hMass)
  have h₂ : 0 < (k-4*q)*S := mul_pos (sub_pos.mpr hbad) hS
  nlinarith

def A : Finset (ℤ × ℤ) := {(-17,-7),(13,18),(-10,22)}
def B : Finset (ℤ × ℤ) := {(1,45),(-11,25),(-48,-3)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

theorem palette :
    A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
    (A.product B).image (fun z => sq z.1 z.2) =
      {13,397,793,868,1101,1119,1197,2092,2881} := by decide

def residues7 : Finset (ℕ × ℕ) :=
  ((Finset.range 7).product (Finset.range 7)).filter fun z =>
    ((z.1 ∈ ({2,4} : Finset ℕ)) ↔ z.2 ∉ ({1,6} : Finset ℕ)) ∧
      (11-z.1)*(11-z.2)%7 = 6

def residues13 : Finset (ℕ × ℕ) :=
  ((Finset.range 13).product (Finset.range 13)).filter fun z =>
    ((z.1 ∈ ({1,9,10,11} : Finset ℕ)) ↔ z.2 ∉ ({3,6,7,8} : Finset ℕ)) ∧
      (14-z.1)*(24-z.2)%13 = 12

theorem residue_counts : residues7.card = 1 ∧ residues13.card = 1 := by decide

theorem strict_circle_comparison :
    (3^3*2092^3 : ℕ) < 91^6 ∧ 91^6 ≤ (4*2092)^3 := by decide

end W32PinnedCircle


namespace W32UnitStripOrbit

def norm (x y : ℤ) : ℤ := x^2-x*y+y^2

theorem rotation_preserves (x y : ℤ) :
    norm (x-y) x = norm x y := by
  unfold norm
  ring

theorem conjugate_product_norm (a b c d : ℤ) :
    norm (a*(c-d)+b*d) (b*c-a*d) = norm a b * norm c d := by
  unfold norm
  ring

theorem trace_relation (x y : ℤ) :
    2*x-y = (x+y)+(x-2*y) := by ring

theorem trace_squares (x y : ℤ) :
    (2*x-y)^2+(x+y)^2+(x-2*y)^2 = 6*norm x y := by
  unfold norm
  ring

theorem squared_distance_trace (a b c d : ℤ) :
    norm (a-c) (b-d) =
      norm a b+norm c d-(2*(a*(c-d)+b*d)-(b*c-a*d)) := by
  unfold norm
  ring

theorem fingerprint_product (a b c d : ℤ) :
    (2*(a*(c-d)+b*d)-(b*c-a*d))^2+
    ((a*(c-d)+b*d)+(b*c-a*d))^2+
    ((a*(c-d)+b*d)-2*(b*c-a*d))^2 =
      6*norm a b*norm c d := by
  unfold norm
  ring

def A : Finset (ℤ × ℤ) :=
  {(-16,-14),(-2,-16),(14,-2),(16,14),(2,16),(-14,2),
   (-16,-2),(-14,-16),(2,-14),(16,2),(14,16),(-2,14)}

def B : Finset (ℤ × ℤ) :=
  {(-15,-7),(-8,-15),(7,-8),(15,7),(8,15),(-7,8),
   (-15,-8),(-7,-15),(8,-7),(15,8),(7,15),(-8,7)}

def sq (a b : ℤ × ℤ) : ℤ := norm (a.1-b.1) (a.2-b.2)

def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem witness_palette :
    A.card = 12 ∧ B.card = 12 ∧ Disjoint A B ∧
    labels = {31,43,73,91,337,367,427,457,703,721,751,763} := by decide

end W32UnitStripOrbit


namespace W32TriadStrip

def norm (x y : ℤ) : ℤ := x^2 - x*y + y^2
def l0 (a b c d : ℤ) : ℤ := norm (a-c) (b-d)
def l1 (a b c d : ℤ) : ℤ := norm (a+d) (b-c+d)
def l2 (a b c d : ℤ) : ℤ := norm (a+c-d) (b+c)

theorem triad_sum (a b c d : ℤ) :
    l0 a b c d + l1 a b c d + l2 a b c d =
      3*(norm a b + norm c d) := by
  unfold l0 l1 l2 norm
  ring

theorem triad_variance (a b c d : ℤ) :
    3*(l0 a b c d ^ 2 + l1 a b c d ^ 2 + l2 a b c d ^ 2) -
      (l0 a b c d + l1 a b c d + l2 a b c d)^2 =
      18*norm a b*norm c d := by
  unfold l0 l1 l2 norm
  ring

theorem triad_cubic_product (a b c d : ℤ) :
    l0 a b c d * l1 a b c d * l2 a b c d =
      norm (a^3-3*a*b^2+b^3-(c^3-3*c*d^2+d^3))
        (3*a^2*b-3*a*b^2-(3*c^2*d-3*c*d^2)) := by
  unfold l0 l1 l2 norm
  ring

theorem triad_diff1 (a b c d : ℤ) :
    l1 a b c d - l0 a b c d = 3*(a*(c-d)+b*d-(b*c-a*d)) := by
  unfold l0 l1 norm
  ring

theorem triad_diff2 (a b c d : ℤ) :
    l2 a b c d - l0 a b c d = 3*(a*(c-d)+b*d) := by
  unfold l0 l2 norm
  ring

theorem triad_common_mod3 (a b c d : ℤ) :
    (3 : ℤ) ∣ (l1 a b c d - l0 a b c d) ∧
    (3 : ℤ) ∣ (l2 a b c d - l0 a b c d) := by
  constructor
  · exact ⟨a*(c-d)+b*d-(b*c-a*d), triad_diff1 a b c d⟩
  · exact ⟨a*(c-d)+b*d, triad_diff2 a b c d⟩

def A : Finset (ℤ × ℤ) :=
  {(-10,-5),(5,-5),(5,10),(-6,-11),(11,5),(-5,6)}
def B : Finset (ℤ × ℤ) :=
  {(-8,-2),(2,-6),(6,8),(-5,-2),(2,-3),(3,5)}
def labels : Finset ℤ :=
  (A.product B).image (fun z => norm (z.1.1-z.2.1) (z.1.2-z.2.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem witness_palette :
    A.card = 6 ∧ B.card = 6 ∧ Disjoint A B ∧
    labels = {7,19,49,64,73,103,124,139,157,193,217,277} := by decide

end W32TriadStrip


namespace W32ValuationSpread

theorem secant_identity {R : Type*} [CommRing R]
    (z w zc wc L : R) (hz : z*zc=L) (hw : w*wc=L) :
    ((z-w)*(zc-wc))*z*w = -L*(z-w)^2 := by
  have h : (zc-wc)*z*w = L*w-L*z := by
    calc
      (zc-wc)*z*w = (z*zc)*w-(w*wc)*z := by ring
      _ = L*w-L*z := by rw [hz, hw]
  calc
    ((z-w)*(zc-wc))*z*w = (z-w)*((zc-wc)*z*w) := by ring
    _ = -L*(z-w)^2 := by rw [h]; ring

theorem spread_unequal (s e f : ℤ) :
    s-e-f+2*min e f = s-|e-f| := by
  rcases le_total e f with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem cut_capacity (k h : ℤ) : 4*(h*(k-h)) ≤ k^2 := by
  nlinarith [sq_nonneg (k-2*h)]

theorem cancel_certificate (D inertPart B T : ℝ) (C f g : ℕ)
    (hI : 0 < inertPart) (hB : 0 < B) (hc : C=f+g)
    (h : D*inertPart^C*B^f ≤ T*(inertPart*B)^C) :
    D ≤ T*B^g := by
  have hp : B^C=B^f*B^g := by rw [hc, pow_add]
  have hh : D*(inertPart^C*B^f) ≤ (T*B^g)*(inertPart^C*B^f) := by
    calc
      D*(inertPart^C*B^f) = D*inertPart^C*B^f := by ring
      _ ≤ T*(inertPart*B)^C := h
      _ = (T*B^g)*(inertPart^C*B^f) := by rw [mul_pow, hp]; ring
  by_contra! hn
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hn (by positivity))

theorem mass_cap (k S B q ell : ℝ)
    (hk : 0 ≤ k) (hS : 0 < S) (hq : 0 < q)
    (hm : q*B ≤ S) (he : ell ≤ S)
    (hBudget : k*(2*S-q*B) ≤ 4*q*(S+ell)) :
    k ≤ 8*q := by
  by_contra! hbad
  have h₁ : 0 ≤ k*(S-q*B) := mul_nonneg hk (sub_nonneg.mpr hm)
  have h₂ : 0 ≤ 4*q*(S-ell) := mul_nonneg (by positivity) (sub_nonneg.mpr he)
  have h₃ : 0 < (k-8*q)*S := mul_pos (sub_pos.mpr hbad) hS
  nlinarith only [hBudget, h₁, h₂, h₃]

def A : Finset (ℤ × ℤ) := {(-10,-2),(-2,8),(-2,4),(8,7),(10,2)}
def B : Finset (ℤ × ℤ) := {(-15,-7),(11,6),(15,7),(-14,-3),(-11,-6)}
def sq (a b : ℤ × ℤ) : ℤ :=
    (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette :
    A.card=5 ∧ B.card=5 ∧ Disjoint A B ∧
    labels={13,25,49,91,109,133,147,151,199,247,283,307,337,364,403,481} := by decide

def local13 : Finset (ℕ × ℕ) :=
    ((Finset.range 13).product (Finset.range 13)).filter fun z =>
      ((z.1 ∈ ({1,3,4,9,10,12} : Finset ℕ)) ↔
        z.2 ∉ ({1,3,4,9,10,12} : Finset ℕ)) ∧
      (23-z.1)*(24-z.2)%13=12

set_option maxRecDepth 10000 in
theorem local13_exact : local13 = {(2,3),(3,0),(11,10)} := by decide

theorem actual_fiber :
    (B.filter fun b => sq (-10,-2) b = 25).card = 1 := by decide

theorem strict_certificate :
    (13^4 : ℕ) > 5^5 ∧ 13^4 ≤ 5^5*25^10 := by decide

end W32ValuationSpread

namespace W32WeightedFrontier

-- Exact balancing identity for bucket occupancy k = r*a+t.
theorem bucket_remainder (r a t : ℤ) :
    r*(r*a*(a-1)+2*t*a)-(r*a+t)^2+r*(r*a+t)=t*(r-t) := by ring

theorem bucket_lower (r a t : ℤ) (ht : 0 ≤ t) (htr : t ≤ r) :
    (r*a+t)^2-r*(r*a+t) ≤ r*(r*a*(a-1)+2*t*a) := by
  have h := bucket_remainder r a t
  have hp : 0 ≤ t*(r-t) := mul_nonneg ht (sub_nonneg.mpr htr)
  linarith only [h, hp]

theorem weighted_cap (k A B S ell : ℝ) (hk : 0 < k)
    (hA : 0 < A-B/4)
    (h : k*(k*(A-B/4)) ≤ k*(S+ell)) :
    k ≤ (S+ell)/(A-B/4) := by
  apply (le_div_iff₀ hA).2
  by_contra! hn
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hn hk)

end W32WeightedFrontier

namespace W32ThinFrontierWitness

def A : Finset (ℤ × ℤ) := {(7,-1),(-5,-9),(9,8),(-6,9),(17,6),(-8,-18),(17,19),(2,-19),(-22,-18),(-24,-15),(23,19),(-24,-6),(24,6),(-25,-15),(1,23),(-24,-22),(15,-12),(-25,-22),(-3,22),(16,-12),(-24,1),(-9,-28),(-2,-26),(24,26)}
def B : Finset (ℤ × ℤ) := {(-4,-9),(6,9),(8,-1),(9,9),(11,8),(10,-1),(-12,-9),(11,-1),(0,-15),(-7,-18),(-17,-1),(-18,-1),(16,19),(-1,-19),(-21,-18),(22,6),(22,19),(-14,12),(22,26),(-7,21),(21,28),(-1,-26),(9,-20),(-11,19)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette : A.card=24 ∧ B.card=24 ∧ Disjoint A B ∧
    labels.card=276 ∧ 823 ∈ labels := by decide

theorem strict_product : (5:ℕ)^5 * 823^6 < 7^20 * 13^4 := by norm_num

end W32ThinFrontierWitness

namespace W32AverageCoverage

open scoped BigOperators

theorem sum_pointwise {ι : Type*} (s : Finset ι)
    (k a b ell : ι → ℝ) (S : ℝ)
    (h : ∀ i ∈ s, k i * a i ≤ k i * b i + S + ell i) :
    (∑ i ∈ s, k i * a i) ≤
      (∑ i ∈ s, k i * b i) + (s.card : ℝ) * S + ∑ i ∈ s, ell i := by
  calc
    _ ≤ ∑ i ∈ s, (k i * b i + S + ell i) := Finset.sum_le_sum h
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

theorem positive_subset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, f i) ≤ C) :
    (∑ i ∈ s, max 0 (f i)) ≤ C := by
  classical
  calc
    _ = ∑ i ∈ s.filter (fun i => 0 ≤ f i), f i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : 0 ≤ f i
      · simp [hp]
      · simp [hp, max_eq_left (le_of_not_ge hp)]
    _ ≤ C := h _ (Finset.filter_subset _ _)

theorem uniform_average_bound (N K A S ell W : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hW : A/2 ≤ W) (hell : ell ≤ A) (hAS : A ≤ S)
    (h : N*W ≤ K*(S+ell)) :
    N*A ≤ 4*K*S := by
  have h1 := mul_le_mul_of_nonneg_left hW hN
  have h2 : S+ell ≤ 2*S := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hK
  nlinarith only [h1, h, h3]

theorem mismatch_rate (a b : ℝ) :
    a*(1-b)+(1-a)*b = (1-(2*a-1)*(2*b-1))/2 := by ring

theorem mismatch_half (a b : ℝ) (h : (2*a-1)*(2*b-1) ≤ 0) :
    1/2 ≤ a*(1-b)+(1-a)*b := by
  rw [mismatch_rate]
  linarith

end W32AverageCoverage

namespace W32AffineSingletonWitness

def A : Finset (ℤ × ℤ) := {(-711,219),(-1544,-58),(434,-630),(-378,-1249),(722,1193),(-733,287),(4,803),(351,1647),(48,-619),(148,275),(319,-688),(1225,767),(598,996),(-1310,-344),(-519,-514),(-612,-144)}
def B : Finset (ℤ × ℤ) := {(585,866),(-525,1145),(-662,-579),(150,40),(1143,342),(356,223),(948,506),(898,903),(-696,-72),(-796,-966),(-834,-752),(374,1188),(1126,235),(-214,803),(-335,689),(-1261,503)}
def sq (a b : ℤ × ℤ) : ℤ :=
    (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def zeroCount (p : ℤ) : ℕ :=
    ((A.product B).filter (fun z => sq z.1 z.2 % p = 0)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette : A.card=16 ∧ B.card=16 ∧ Disjoint A B ∧
    labels.card=182 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem zero_counts : zeroCount 7 = 128 ∧ zeroCount 13 = 128 ∧
    zeroCount 109 = 128 ∧ zeroCount 127 = 128 := by decide

set_option maxRecDepth 10000 in
theorem strict_power_certificate :
    (1259713:ℕ)^20 * 3^12 > 9909652^16 * 19^12 := by decide

end W32AffineSingletonWitness

namespace W32TernaryCore

theorem mandatory_mass_identity
    (a₁ a₂ c b₁ b₂ d : ℝ)
    (ha : a₁+a₂+c=1) (hb : b₁+b₂+d=1) :
    c+d+a₁*b₁+a₂*b₂ = 1-(a₁*b₂+a₂*b₁)+c*d := by
  have ha' : a₁+a₂=1-c := by linarith
  have hb' : b₁+b₂=1-d := by linarith
  have h : (a₁+a₂)*(b₁+b₂)=(1-c)*(1-d) := by rw [ha', hb']
  nlinarith only [h]

theorem combined_budget (S U E W N K ell D : ℝ)
    (hN : 0 ≤ N) (hE : S-W+U ≤ E) (hD : E ≤ D)
    (h : N*(W-E/4) ≤ K*(S+ell)) :
    N*(S+U-5*D/4) ≤ K*(S+ell) := by
  have h1 : S+U-5*D/4 ≤ W-E/4 := by linarith
  exact le_trans (mul_le_mul_of_nonneg_left h1 hN) h

end W32TernaryCore

namespace W32CoreFiber

theorem norm_step (x y u v p : ℤ) :
    (x+p*u)^2-(x+p*u)*(y+p*v)+(y+p*v)^2-(x^2-x*y+y^2) =
      p*((2*x-y)*u+(2*y-x)*v+p*(u^2-u*v+v^2)) := by ring

theorem gradient_nonzero {F : Type*} [Field F] (x y : F)
    (htwo : (2 : F) ≠ 0) (hn : x*x-x*y+y*y ≠ 0) :
    2*x-y ≠ 0 ∨ 2*y-x ≠ 0 := by
  by_cases h : 2*x-y = 0
  · right
    intro h'
    have hp : (2 : F)*(x*x-x*y+y*y) = 0 := calc
      _ = x*(2*x-y)+y*(2*y-x) := by ring
      _ = 0 := by simp [h, h']
    exact hn ((mul_eq_zero.mp hp).resolve_left htwo)
  · exact Or.inl h

theorem kernel_det {F : Type*} [Field F] (x y u v s t : F)
    (h : x ≠ 0 ∨ y ≠ 0) (h₁ : x*u+y*v=0) (h₂ : x*s+y*t=0) :
    u*t-v*s=0 := by
  rcases h with hx | hy
  · have hp : x*(u*t-v*s)=0 := calc
      _ = (x*u+y*v)*t-(x*s+y*t)*v := by ring
      _ = 0 := by simp [h₁,h₂]
    exact (mul_eq_zero.mp hp).resolve_left hx
  · have hp : y*(u*t-v*s)=0 := calc
      _ = u*(x*s+y*t)-s*(x*u+y*v) := by ring
      _ = 0 := by simp [h₁,h₂]
    exact (mul_eq_zero.mp hp).resolve_left hy

theorem unique_on_axes {F : Type*} [Field F] (x y z u v : F)
    (hx : x ≠ 0) (hyz : y=0 ∨ z=0) (huv : u=0 ∨ v=0)
    (hn : (x-y)*z ≠ 0) (he : (x-y)*z=(x-u)*v) :
    y=u ∧ z=v := by
  have hz : z ≠ 0 := by
    intro h
    exact hn (by rw [h, mul_zero])
  have hv : v ≠ 0 := by
    intro h
    exact hn (by rw [he, h, mul_zero])
  have hy : y=0 := hyz.resolve_right hz
  have hu : u=0 := huv.resolve_right hv
  subst y
  subst u
  simp only [sub_zero] at he
  have hp : x*(z-v)=0 := by rw [mul_sub, he, sub_self]
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hx)⟩

theorem determinant_factor (p u v s t : ℤ) :
    (p*u)*(p*t)-(p*v)*(p*s)=p^2*(u*t-v*s) := by ring

theorem triple_factor (p u v s t d : ℤ) (h : u*t-v*s=p*d) :
    (p*u)*(p*t)-(p*v)*(p*s)=p^3*d := by
  rw [determinant_factor, h]
  ring

end W32CoreFiber

namespace W32SeparatedCoreWitness

def A : Finset (ℤ × ℤ) := {(-5582,-3543),(-5518,-1711),(-4861,-4923),(-3543,-5582),(-153,4814),(-2238,-5611),(-5518,-3807),(-3543,2039),(-5611,-3373),(-4861,62),(-3807,1711),(-2238,3373),(-153,-4967),(-3807,-5518),(-5611,-2238),(-5582,-2039)}
def B : Finset (ℤ × ℤ) := {(-5314,-4317),(-5633,-3186),(-5186,-4533),(-5314,-997),(-5361,-1138),(-1227,-5389),(-3186,-5633),(-4223,-5361),(-5186,-653),(-3186,2447),(-4223,1138),(-5389,-4162),(-1227,4162),(-5633,-2447),(-5389,-1227),(0,0)}
def sq (a b : ℤ × ℤ) : ℤ :=
    (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def zeroCount (p : ℤ) : ℕ :=
    ((A.product B).filter (fun z => sq z.1 z.2 % p = 0)).card

def eligible (a : ℤ × ℤ) : Prop :=
    ((a.1+2*a.2)%7=0 ∨ (a.1+4*a.2)%7=0) ∧
    ((a.1+3*a.2)%13=0 ∨ (a.1+9*a.2)%13=0) ∧
    ((a.1+7*a.2)%19=0 ∨ (a.1+11*a.2)%19=0) ∧
    ((a.1+45*a.2)%109=0 ∨ (a.1+63*a.2)%109=0) ∧
    ((a.1+19*a.2)%127=0 ∨ (a.1+107*a.2)%127=0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette : A.card=16 ∧ B.card=16 ∧ Disjoint A B ∧
    labels.card=79 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem zero_counts : zeroCount 7=136 ∧ zeroCount 13=136 ∧
    zeroCount 19=136 ∧ zeroCount 109=136 ∧ zeroCount 127=136 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem primitive_pair :
    (39567 : ℤ) ∈ labels ∧ (384475 : ℤ) ∈ labels ∧
    Nat.gcd 39567 384475=1 := by decide

end W32SeparatedCoreWitness

namespace W32CollisionCover

def norm (x y : ℤ) : ℤ := x^2-x*y+y^2

def bilinear (u v s t : ℤ) : ℤ := (2*u-v)*s+(2*v-u)*t

theorem norm_positive (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < norm x y := by
  unfold norm
  rcases h with hx | hy
  · nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_pos_of_ne_zero hx]
  · nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_pos_of_ne_zero hy]

theorem gram_identity (u v s t : ℤ) :
    4*norm u v*norm s t = (bilinear u v s t)^2+3*(u*t-v*s)^2 := by
  unfold norm bilinear
  ring

theorem midpoint_four_norms (x y u v s t : ℤ)
    (hu : u ≠ 0 ∨ v ≠ 0) (hs : s ≠ 0 ∨ t ≠ 0)
    (h1 : norm (x+u) (y+v)=norm x y)
    (h2 : norm (x-s) (y-t)=norm x y)
    (h3 : norm (x+u-s) (y+v-t)=norm x y) :
    2*x+u-s=0 ∧ 2*y+v-t=0 := by
  have huv : bilinear u v s t = 0 := by
    unfold norm at h1 h2 h3
    unfold bilinear
    nlinarith only [h1,h2,h3]
  have hU : bilinear u v (2*x+u-s) (2*y+v-t)=0 := by
    unfold norm at h1
    unfold bilinear at huv ⊢
    nlinarith only [h1,huv]
  have hV : bilinear s t (2*x+u-s) (2*y+v-t)=0 := by
    unfold norm at h2
    unfold bilinear at huv ⊢
    nlinarith only [h2,huv]
  have hd : u*t-v*s ≠ 0 := by
    intro he
    have hid := gram_identity u v s t
    rw [huv,he] at hid
    have hp : 0 < 4*norm u v*norm s t :=
      mul_pos (mul_pos (by norm_num) (norm_positive u v hu)) (norm_positive s t hs)
    nlinarith only [hid,hp]
  have hD : 3*(u*t-v*s) ≠ 0 := mul_ne_zero (by norm_num) hd
  have hx : (3*(u*t-v*s))*(2*x+u-s)=0 := calc
    _ = (2*t-s)*bilinear u v (2*x+u-s) (2*y+v-t) -
        (2*v-u)*bilinear s t (2*x+u-s) (2*y+v-t) := by unfold bilinear; ring
    _ = 0 := by simp [hU,hV]
  have hy : (3*(u*t-v*s))*(2*y+v-t)=0 := calc
    _ = (2*u-v)*bilinear s t (2*x+u-s) (2*y+v-t) -
        (2*s-t)*bilinear u v (2*x+u-s) (2*y+v-t) := by unfold bilinear; ring
    _ = 0 := by simp [hU,hV]
  exact ⟨(mul_eq_zero.mp hx).resolve_left hD, (mul_eq_zero.mp hy).resolve_left hD⟩

theorem midpoint_residue_eq {F : Type*} [Field F] (x y : F)
    (htwo : (2 : F) ≠ 0) (h : x+x=y+y) : x=y := by
  have hp : (2 : F)*(x-y)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left htwo)

theorem nonzero_midpoint_obstruction {F : Type*} [Field F]
    (x y s t : F) (htwo : (2 : F) ≠ 0)
    (hx : x+x=s+s) (_hy : y+y=t+t)
    (hn : (x-s)*(y-t) ≠ 0) : False := by
  have h := midpoint_residue_eq x s htwo hx
  exact hn (by rw [h,sub_self,zero_mul])

theorem sharp_path_norms (q : ℤ) :
    norm 1 q = q^2-q+1 ∧ norm (1-q) (-q) = q^2-q+1 ∧
    norm (1+q) (3*q) = 7*q^2-q+1 := by
  unfold norm
  constructor
  · ring
  constructor <;> ring

end W32CollisionCover

namespace W32CollisionWitness

def A : Finset (ℤ × ℤ) := {(1,3),(8,17),(0,0)}
def B : Finset (ℤ × ℤ) := {(2,10),(9,24),(7,0)}
def sq (a b : ℤ × ℤ) : ℤ :=
  W32CollisionCover.norm (a.1-b.1) (a.2-b.2)
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def nondiv : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (A.product B).filter (fun z => sq z.1 z.2 % 7 ≠ 0)
def exactL : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (A.product B).filter (fun z => sq z.1 z.2 = 43)

theorem exact_palette : A.card=3 ∧ B.card=3 ∧ Disjoint A B ∧
    labels={43,337,63,273,84,441,49} := by decide

theorem nondiv_counts : nondiv.card=4 ∧ exactL.card=3 ∧
    (nondiv.image (fun z => sq z.1 z.2)) = {43,337} := by decide

theorem primitive : Nat.gcd 43 337=1 ∧ (43:ℤ)∈labels ∧ (337:ℤ)∈labels := by decide

end W32CollisionWitness


namespace W32FourFiber

theorem four_norms (q : ℤ) :
    (2-q^2)^2-(2-q^2)*(-q^2+3*q)+(-q^2+3*q)^2 =
      (q^2-q+1)*(q^2-2*q+4) ∧
    (q^2-q+2)^2-(q^2-q+2)*q+q^2 =
      (q^2-q+1)*(q^2-2*q+4) ∧
    (q^2-2*q+2)^2-(q^2-2*q+2)*(-q)+(-q)^2 =
      (q^2-q+1)*(q^2-2*q+4) ∧
    (2-3*q)^2-(2-3*q)*(q^2-3*q)+(q^2-3*q)^2 =
      (q^2-q+1)*(q^2-2*q+4) := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem exact_valuation_determinant (q : ℤ) :
    ((q^2-q+2)-(2-q^2))*((-q)-(-q^2+3*q)) -
    (q-(-q^2+3*q))*((q^2-2*q+2)-(2-q^2)) = -3*q^3 := by ring

theorem larger_determinant (q : ℤ) :
    ((q^2-q+2)-(2-q^2))*((q^2-3*q)-(-q^2+3*q)) -
    (q-(-q^2+3*q))*((2-3*q)-(2-q^2)) = 3*(q-3)*q^3 := by ring

end W32FourFiber

namespace W32TranslationPatch

def norm (x y : ℤ) : ℤ := x^2-x*y+y^2

theorem patch_norm (q i j : ℤ) :
    norm (2-q^2+i*(2*q^2-q)+j*(2*q^2-2*q))
      (3*q-q^2+i*(q^2-2*q)+j*(q^2-4*q)) =
    (q^2-q+1)*(q^2-2*q+4)+3*q^2*
      (q^2*(i+j)*(i+j-1)-q*(i+2*j)*(i+j-1)
        +(i+2*j)^2-3*(i+2*j)+2*(i+j)) := by
  unfold norm
  ring

theorem patch_det (q : ℤ) :
    (2*q^2-q)*(q^2-4*q)-(q^2-2*q)*(2*q^2-2*q) = -3*q^3 := by
  ring

theorem leading_factor (s u : ℤ) :
    s*(s-1)-u*(u-1) = (s-u)*(s+u-1) := by ring

theorem constant_factor (h k : ℤ) :
    (h^2-3*h)-(k^2-3*k) = (h-k)*(h+k-3) := by ring

theorem mirrored_constant (s h k : ℤ) (he : s*h+s*k-h=0) :
    s^2*((h^2-3*h+2*s)-(k^2-3*k+2*(1-s))) =
      (s-h)*(2*s-1)*(2*s-h) := by
  calc
    _ = (s-h)*(2*s-1)*(2*s-h)+(s*h+s*k-h)*(s*h-s*k+3*s-h) := by ring
    _ = _ := by rw [he, zero_mul, add_zero]

theorem same_level_middle (s h k : ℤ) (hs : s ≠ 1)
    (he : h*(s-1)=k*(s-1)) : h=k := by
  have h0 : (h-k)*(s-1)=0 := by
    rw [sub_mul,he,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hs))

end W32TranslationPatch

namespace W32TranslationWitness

def A : Finset (ℤ × ℤ) := {(2,-1),(86,20),(93,34),(177,55),(0,0),(7,0),(0,7)}
def B : Finset (ℤ × ℤ) := {(-45,-29),(39,-8),(46,6),(130,27),(14,0),(0,14),(7,7)}
def sq (a b : ℤ × ℤ) : ℤ := W32TranslationPatch.norm (a.1-b.1) (a.2-b.2)
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

theorem exact_palette : A.card=7 ∧ B.card=7 ∧ Disjoint A B ∧ labels.card=33 := by decide

theorem exact_edges :
    ((A.product B).filter (fun z => sq z.1 z.2=1677)).card=8 ∧
    ((A.product B).filter (fun z => sq z.1 z.2 % 7=0)).card=33 := by decide

theorem primitive : (49:ℤ)∈labels ∧ (1236:ℤ)∈labels ∧ Nat.gcd 49 1236=1 := by decide

end W32TranslationWitness


namespace W32CorrelatedCell

def norm (x y : ℤ) : ℤ := x^2 - x*y + y^2

def det (x y u v : ℤ) : ℤ := x*v-y*u

theorem perpendicular_step (x y u v p q i j : ℤ) :
    det x y (q*i*x+p*j*u) (q*i*y+p*j*v) = p*j*det x y u v := by
  unfold det
  ring

theorem norm_det_identity (x y u v : ℤ) :
    4*norm x y*norm u v =
      (2*x*u-x*v-y*u+2*y*v)^2 + 3*(det x y u v)^2 := by
  unfold norm det
  ring

theorem reflected_sum (x y u v : ℤ) :
    det x y u v + det x y (u-v) (-v) = -y*(2*u-v) := by
  unfold det
  ring

theorem reflected_difference (x y u v : ℤ) :
    det x y u v - det x y (u-v) (-v) = (2*x-y)*v := by
  unfold det
  ring

theorem abs_sum_of_signed_bounds (s t M : ℝ)
    (h1 : |s-t| ≤ M) (h2 : |s+t| ≤ M) : |s|+|t| ≤ M := by
  have h1a : s-t ≤ M := (le_abs_self _).trans h1
  have h1b : -(s-t) ≤ M := (neg_le_abs _).trans h1
  have h2a : s+t ≤ M := (le_abs_self _).trans h2
  have h2b : -(s+t) ≤ M := (neg_le_abs _).trans h2
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg hs, abs_of_nonneg ht]
    exact h2a
  · rw [abs_of_nonneg hs, abs_of_nonpos ht]
    linarith
  · rw [abs_of_nonpos hs, abs_of_nonneg ht]
    linarith
  · rw [abs_of_nonpos hs, abs_of_nonpos ht]
    linarith

theorem norm_bound_of_reflected_det (a b c d M : ℝ)
    (ha : (1/2 : ℝ) ≤ |a|) (hb : (1/2 : ℝ) ≤ |b|)
    (h1 : |a*d-b*c| ≤ M) (h2 : |a*d+b*c| ≤ M) :
    c^2+d^2 ≤ 4*M^2 := by
  have h := abs_sum_of_signed_bounds (a*d) (b*c) M h1 h2
  rw [abs_mul, abs_mul] at h
  have hc := mul_le_mul_of_nonneg_right ha (abs_nonneg d)
  have hd := mul_le_mul_of_nonneg_right hb (abs_nonneg c)
  have hs : |c|+|d| ≤ 2*M := by linarith
  have hm : 0 ≤ M := (abs_nonneg _).trans h1
  have hn : 0 ≤ 2*M+(|c|+|d|) := by positivity
  have hp := mul_nonneg (sub_nonneg.mpr hs) hn
  nlinarith [sq_abs c, sq_abs d, mul_nonneg (abs_nonneg c) (abs_nonneg d)]

theorem wrapped_example :
    norm 24 1 = 553 ∧ norm 217 9 = 45217 ∧
    det 24 1 217 9 = -1 ∧ det 24 1 208 (-9) = -424 ∧
    45217 ≤ 3*(det 24 1 208 (-9))^2 := by
  norm_num [norm, det]

end W32CorrelatedCell



namespace W32Multiblock

open scoped BigOperators

theorem high_of_product (q a b : ℝ) (hq : 0 < q) (hb : 0 ≤ b)
    (h : q^2 ≤ a*b) : q ≤ a ∨ q ≤ b := by
  by_contra! hn
  have h1 : 0 ≤ (q-a)*b := mul_nonneg (sub_nonneg.mpr hn.1.le) hb
  have h2 : 0 < q*(q-b) := mul_pos hq (sub_pos.mpr hn.2)
  nlinarith

theorem far_pair_cover {α : Type*} (w : α → α → ℝ) (t u v : α) (q : ℝ)
    (hq : 0 < q) (hpos : 0 ≤ w t v)
    (htri : w u v ≤ w t u*w t v) (hfar : q^2 ≤ w u v) :
    q ≤ w t u ∨ q ≤ w t v := by
  exact high_of_product q (w t u) (w t v) hq hpos (hfar.trans htri)

def bitWeight (p : ℝ) (a b : Bool) : ℝ := if a=b then 1 else p

theorem bit_weight_triangle (p : ℝ) (hp : 1 ≤ p) (a b c : Bool) :
    bitWeight p a c ≤ bitWeight p a b * bitWeight p b c := by
  have hpp : 1 ≤ p*p := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp)]
  cases a <;> cases b <;> cases c <;> simp [bitWeight] <;> linarith

theorem bit_weight_flip (p : ℝ) (a b : Bool) :
    bitWeight p a b * bitWeight p a (!b) = p := by
  cases a <;> cases b <;> simp [bitWeight]

/-- Disjoint attained fingerprint palettes can be summed, regardless of overlap
within a fingerprint class. -/
theorem fingerprint_sum_le_card {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset ι) (L : Finset α) (C : ι → Finset α) (f : α → ι)
    (hsub : ∀ i ∈ D, C i ⊆ L)
    (hf : ∀ i ∈ D, ∀ x ∈ C i, f x = i)
    (lb : ι → ℕ) (hlb : ∀ i ∈ D, lb i ≤ (C i).card) :
    (∑ i ∈ D, lb i) ≤ L.card := by
  classical
  have hd : (D : Set ι).PairwiseDisjoint C := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact hij ((hf i hi x hxi).symm.trans (hf j hj x hxj))
  have hU : D.biUnion C ⊆ L := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi hxi
  calc
    (∑ i ∈ D, lb i) ≤ ∑ i ∈ D, (C i).card := Finset.sum_le_sum hlb
    _ = (D.biUnion C).card := (Finset.card_biUnion hd).symm
    _ ≤ L.card := Finset.card_le_card hU

/-- Each disjoint far pair forces a distinct high vertex. -/
theorem matching_high_count {α : Type*} [DecidableEq α]
    (S : Finset α) (E : Finset (α × α)) (high : α → Prop) [DecidablePred high]
    (hends : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (hcover : ∀ e ∈ E, high e.1 ∨ high e.2)
    (hdisj : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ x,
      (x=e.1 ∨ x=e.2) → ¬ (x=e'.1 ∨ x=e'.2)) :
    E.card ≤ (S.filter high).card := by
  let pick : α × α → α := fun e => if high e.1 then e.1 else e.2
  have hp (e : α × α) : pick e=e.1 ∨ pick e=e.2 := by
    by_cases h : high e.1
    · left; simp [pick, h]
    · right; simp [pick, h]
  apply Finset.card_le_card_of_injOn pick
  · intro e he
    apply Finset.mem_filter.mpr
    constructor
    · rcases hp e with h | h
      · rw [h]; exact (hends e he).1
      · rw [h]; exact (hends e he).2
    · by_cases h : high e.1
      · change high (if high e.1 then e.1 else e.2)
        rw [if_pos h]
        exact h
      · change high (if high e.1 then e.1 else e.2)
        rw [if_neg h]
        exact (hcover e he).resolve_left h
  · intro e he e' he' heq
    by_contra hne
    apply hdisj e he e' he' hne (pick e) (hp e)
    rw [heq]
    exact hp e'

end W32Multiblock

namespace W32MultiblockWitness

def A : Finset (ℤ × ℤ) :=
  {(283,-2924),(-2924,-3207),(3207,283),(-3207,-283),(2924,3207),
    (-2924,283),(-2697,-3349),(-3349,-2697)}
def B : Finset (ℤ × ℤ) :=
  {(1051,3463),(3463,2412),(-2412,1051),(2412,-1051),(-3463,-2412),
    (3463,1051),(2076,3533),(3533,2076)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def fingerprint (L : ℤ) : ℕ := Nat.gcd 9457357 L.toNat
def part (d : ℕ) : Finset ℤ := labels.filter (fun L => fingerprint L=d)

theorem exact_palette : A.card=8 ∧ B.card=8 ∧ Disjoint A B ∧ labels.card=33 := by decide

theorem exact_parts : (part 1351051).card=6 ∧ (part 727489).card=5 ∧
    (part 91819).card=5 ∧ (part 1009).card=1 ∧ (part 9373).card=1 ∧
    (part 103).card=5 ∧ (part 13).card=5 ∧ (part 7).card=5 := by decide

theorem pinned_injective_counts :
    (A.filter (fun a => (B.image (sq a)).card=8)).card=8 ∧
    (B.filter (fun b => (A.image (fun a => sq a b)).card=8)).card=8 := by decide

theorem primitive : (126711 : ℤ) ∈ labels ∧ (458752 : ℤ) ∈ labels ∧
    Nat.gcd 126711 458752=1 := by decide

end W32MultiblockWitness


namespace W32LineSupport

theorem equal_product_decoder {F : Type*} [Field F] (a b x y : F)
    (hab : a ≠ b) (h : (a-b)*x = (a-b)*y) : x = y := by
  have hz : (a-b)*(x-y)=0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))

theorem eisenstein_scaled_norm (p x y : ℤ) :
    (p*x)^2-(p*x)*(p*y)+(p*y)^2 = p^2*(x^2-x*y+y^2) := by ring

theorem support_intersection_lower (b h a c i : ℕ)
    (ha : h ≤ a) (hc : h ≤ c) (hu : a+c ≤ b+i) : 2*h ≤ b+i := by omega

theorem weight_surplus_le_pairs (r : ℕ) (hr : 1 ≤ r) :
    2*(r-1) ≤ r*(r-1) := by
  by_cases h : r=1
  · simp [h]
  · have hh : 2 ≤ r := by omega
    exact Nat.mul_le_mul_right (r-1) hh

theorem pair_union_lower {α : Type*} [DecidableEq α] (A B : Finset α)
    (a b c : ℕ) (ha : a ≤ A.card) (hb : b ≤ B.card) (hc : (A ∩ B).card ≤ c) :
    a+b ≤ (A ∪ B).card+c := by
  have h := Finset.card_union_add_card_inter A B
  omega

end W32LineSupport

namespace W32LineEnvelopeWitness

def E (d : ℕ) : Finset ℕ := (Finset.Icc 29 35).filter (fun l => d ∣ l)

theorem exact_envelopes : E 2 = {30,32,34} ∧ E 3 = {30,33} ∧ E 5 = {30,35} := by decide

theorem pairwise_intersections :
    (E 2 ∩ E 3).card=1 ∧ (E 2 ∩ E 5).card=1 ∧ (E 3 ∩ E 5).card=1 := by decide

end W32LineEnvelopeWitness

namespace W32AffineValuation
open scoped BigOperators

theorem split_circle_det_identity {R : Type*} [CommRing R]
    (u1 u2 u3 v1 v2 v3 L : R)
    (h1 : u1*v1=L) (h2 : u2*v2=L) (h3 : u3*v3=L) :
    ((u2-u1)*(v3-v1)-(u3-u1)*(v2-v1))*u1*u2*u3 =
      L*(u2-u1)*(u3-u1)*(u3-u2) := by
  calc
    _ = (u2-u1)*u1*u2*(u3*v3)+(u1-u3)*u1*u3*(u2*v2)+
        (u3-u2)*u2*u3*(u1*v1) := by ring
    _ = _ := by rw [h1,h2,h3]; ring

theorem triple_factor_dvd (p u1 u2 u3 v1 v2 v3 L : ℤ)
    (h1 : u1*v1=L) (h2 : u2*v2=L) (h3 : u3*v3=L)
    (ha : p ∣ u2-u1) (hb : p ∣ u3-u1) (hc : p ∣ u3-u2) :
    L*p^3 ∣ ((u2-u1)*(v3-v1)-(u3-u1)*(v2-v1))*u1*u2*u3 := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  refine ⟨a*b*c, ?_⟩
  rw [split_circle_det_identity u1 u2 u3 v1 v2 v3 L h1 h2 h3, ha,hb,hc]
  ring

theorem eisenstein_norm_mul (a b x y : ℤ) :
    (a*x-b*y)^2-(a*x-b*y)*(a*y+b*x-b*y)+(a*y+b*x-b*y)^2 =
      (a^2-a*b+b^2)*(x^2-x*y+y^2) := by ring

theorem mul_left_injective_of_norm_ne_zero (a b x y u v : ℤ)
    (hn : a^2-a*b+b^2 ≠ 0)
    (h1 : a*x-b*y=a*u-b*v)
    (h2 : a*y+b*x-b*y=a*v+b*u-b*v) : x=u ∧ y=v := by
  have hx : (a^2-a*b+b^2)*(x-u)=0 := by
    linear_combination (a-b)*h1+b*h2
  have hy : (a^2-a*b+b^2)*(y-v)=0 := by
    linear_combination -b*h1+a*h2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)⟩

theorem quota_capacity {α β : Type*} (T : Finset α) (D : Finset β)
    (q : α → ℕ) (c : α → β → ℕ) (C : ℕ)
    (hq : ∀ t ∈ T, q t ≤ ∑ l ∈ D, c t l)
    (hc : ∀ l ∈ D, ∑ t ∈ T, c t l ≤ C) :
    ∑ t ∈ T, q t ≤ D.card*C := by
  calc
    _ ≤ ∑ t ∈ T, ∑ l ∈ D, c t l := Finset.sum_le_sum hq
    _ = ∑ l ∈ D, ∑ t ∈ T, c t l := Finset.sum_comm
    _ ≤ ∑ _l ∈ D, C := Finset.sum_le_sum hc
    _ = _ := by simp

end W32AffineValuation

namespace W32AffineValWitness

def A : Finset (ℤ × ℤ) := {(0,0),(1,0),(0,2),(3,0)}
def B : Finset (ℤ × ℤ) := {(-66,-127),(-94,27),(123,34),(109,111)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A ×ˢ B).image (fun ab => sq ab.1 ab.2)

theorem exact_palette : labels =
    {11476,11791,11811,11881,11892,11997,12103,12109,12127,12217,12319,12483,12757} := by decide

theorem exact_support :
    (A.filter (fun a => (a.1+2*a.2)%7=2)).card=0 ∧
    (B.filter (fun b => (b.1+2*b.2)%7=2)).card=4 := by decide

theorem actual_four_fiber :
    B.card=4 ∧ B.image (sq (0,0))={12103} := by decide

theorem sharp_determinant :
    ((123:ℤ)-(-66))*(111-(-127))-(109-(-66))*(34-(-127))=7^5 ∧
    (7:ℤ)^5 ∣ 16807 ∧ ¬ (7:ℤ)^6 ∣ 16807 := by decide

theorem primitive :
    (12103:ℤ) ∈ labels ∧ (12109:ℤ) ∈ labels ∧ Nat.gcd 12103 12109=1 := by decide

end W32AffineValWitness


namespace W32ParallelOffsets
theorem split_label_difference {R : Type*} [CommRing R]
    (c d v a a' : R) :
    (c-d)*(v-a')-(c-d)*(v-a)=(c-d)*(a-a') := by ring

theorem split_secant_product_dvd (P Q u v : ℤ)
    (hu : P ∣ u) (hv : Q ∣ v) : P*Q ∣ u*v := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a*b, ?_⟩
  rw [ha,hb]
  ring

theorem injective_offset_norm_of_chord_bound (P Q chord : ℤ)
    (hp : 0 < P*Q) (hc : 0 ≤ chord) (hlt : chord < P*Q)
    (hd : P*Q ∣ chord) : chord=0 := by
  obtain ⟨k,hk⟩ := hd
  by_contra h
  have hkpos : 0 < k := by
    by_contra hneg
    have hnon : P*Q*k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (le_of_not_gt hneg)
    omega
  have hge : P*Q ≤ P*Q*k := by
    have h1 : (1:ℤ) ≤ k := by omega
    simpa using mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
  omega
end W32ParallelOffsets

namespace W32ParallelWitness
def A : Finset (ℤ × ℤ) :=
  {(0,0),(-79,-69),(-69,10),(-10,-79),(-20,25),(49,15),(-30,-54),(59,94)}
def B : Finset (ℤ × ℤ) :=
  {(-20,11),(49,1),(-30,-68),(59,80),(-19,-36),(-9,43),(-78,53),(-88,-26)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A ×ˢ B).image (fun ab => sq ab.1 ab.2)
theorem exact_palette : A.card=8 ∧ B.card=8 ∧ labels.card=38 := by decide
theorem exact_activity :
    ((A ×ˢ B).filter (fun ab => sq ab.1 ab.2 % 7=0)).card=36 ∧
    ((A ×ˢ B).filter (fun ab => sq ab.1 ab.2 % 13=0)).card=34 ∧
    ((A ×ˢ B).filter (fun ab => sq ab.1 ab.2 % 61=0)).card=1 := by decide
theorem complete_coverage : ∀ ab ∈ A ×ˢ B,
    sq ab.1 ab.2 % 7=0 ∨ sq ab.1 ab.2 % 13=0 ∨ sq ab.1 ab.2 % 61=0 := by decide
theorem primitive : (196:ℤ) ∈ labels ∧ (247:ℤ) ∈ labels ∧ Nat.gcd 196 247=1 := by decide
end W32ParallelWitness


namespace W32RowColumn
theorem common_displacement (a a' b b' : ℤ) (h : b-a=b'-a') :
    a-a'=b-b' := by omega

theorem eisenstein_norm_product (x y u v : ℤ) :
    (x*u-y*v)^2-(x*u-y*v)*(x*v+y*u-y*v)+(x*v+y*u-y*v)^2 =
      (x^2-x*y+y^2)*(u^2-u*v+v^2) := by ring

theorem eisenstein_norm_nonnegative (x y : ℤ) : 0 ≤ x^2-x*y+y^2 := by
  nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

theorem eisenstein_norm_zero (x y : ℤ) (h : x^2-x*y+y^2=0) : x=0 ∧ y=0 := by
  have hs : x^2+y^2 ≤ 0 := by nlinarith [sq_nonneg (x-y)]
  have hx : x*x=0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y*y=0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy⟩

theorem short_common_chord (M x y : ℤ) (hM : 0<M)
    (hd : M ∣ x^2-x*y+y^2) (hs : x^2-x*y+y^2<M) :
    x=0 ∧ y=0 := by
  apply eisenstein_norm_zero
  apply W32ParallelOffsets.injective_offset_norm_of_chord_bound M 1
  · simpa using hM
  · exact eisenstein_norm_nonnegative x y
  · simpa using hs
  · simpa using hd
end W32RowColumn

namespace W32RowColumnWitness
def A0 : Finset (ℤ × ℤ) := {(-10,-9),(-9,1),(-1,-10),(1,10),(9,-1),(10,9),(-19,-8),(-11,-19)}
def A1 : Finset (ℤ × ℤ) := {(-27,-20),(-20,7),(-7,-27),(7,27),(20,-7),(27,20),(-47,-13),(-34,-47)}
def B0 : Finset (ℤ × ℤ) := {(4,-9),(-9,-13),(13,4),(-13,-4),(9,13),(-4,9),(-5,-22),(17,-5)}
def B1 : Finset (ℤ × ℤ) := {(-9,14),(14,23),(-23,-9),(23,9),(-14,-23),(9,-14),(5,37),(-32,5)}
def A : Finset (ℤ × ℤ) := A0 ∪ A1
def B : Finset (ℤ × ℤ) := B0 ∪ B1
def diff (a b : ℤ × ℤ) : ℤ × ℤ := (b.1-a.1,b.2-a.2)
def sq (a b : ℤ × ℤ) : ℤ := (b.1-a.1)^2-(b.1-a.1)*(b.2-a.2)+(b.2-a.2)^2
def labels : Finset ℤ := (A ×ˢ B).image (fun ab => sq ab.1 ab.2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_palette : A.card=16 ∧ B.card=16 ∧ Disjoint A B ∧ labels.card=73 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem four_vector_injections :
    ((A0 ×ˢ B0).image (fun ab => diff ab.1 ab.2)).card=64 ∧
    ((A0 ×ˢ B1).image (fun ab => diff ab.1 ab.2)).card=64 ∧
    ((A1 ×ˢ B0).image (fun ab => diff ab.1 ab.2)).card=64 ∧
    ((A1 ×ˢ B1).image (fun ab => diff ab.1 ab.2)).card=64 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pair_cover :
    (∀ ab ∈ A0 ×ˢ B0, sq ab.1 ab.2 % 7=0) ∧
    (∀ ab ∈ A0 ×ˢ B1, sq ab.1 ab.2 % 13=0) ∧
    (∀ ab ∈ A1 ×ˢ B0, sq ab.1 ab.2 % 19=0) ∧
    (∀ ab ∈ A1 ×ˢ B1, sq ab.1 ab.2 % 31=0) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem primitive : (13:ℤ) ∈ labels ∧ (19:ℤ) ∈ labels ∧ Nat.gcd 13 19=1 := by decide
end W32RowColumnWitness


namespace W32OrientedCoset

theorem nonzero_left_factor_decode {R : Type*} [CommRing R] [IsDomain R]
    {u v w : R} (hu : u ≠ 0) (he : u*v=u*w) : v=w := by
  have hz : u*(v-w)=0 := by rw [mul_sub, he, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)

theorem split_norm_factor {R : Type*} [CommRing R] (r x y : R)
    (hr : r^2+r+1=0) :
    (x+y*r)*(x+y*(-1-r))=x^2-x*y+y^2 := by
  linear_combination (-y^2) * hr

theorem split_collision_coordinate_decode {F : Type*} [Field F]
    (r x y x' y' : F) (hr : r^2+r+1=0) (hsep : 2*r+1 ≠ 0)
    (h₁ : x+y*r=x'+y'*r) (hnz : x+y*r ≠ 0)
    (hN : x^2-x*y+y^2=x'^2-x'*y'+y'^2) : x=x' ∧ y=y' := by
  have hp : (x+y*r)*(x+y*(-1-r))=(x+y*r)*(x'+y'*(-1-r)) := by
    calc
      _ = x^2-x*y+y^2 := split_norm_factor r x y hr
      _ = x'^2-x'*y'+y'^2 := hN
      _ = (x'+y'*r)*(x'+y'*(-1-r)) := (split_norm_factor r x' y' hr).symm
      _ = _ := by rw [← h₁]
  have h₂ : x+y*(-1-r)=x'+y'*(-1-r) := nonzero_left_factor_decode hnz hp
  have hm : (2*r+1)*(y-y')=0 := by linear_combination h₁ - h₂
  have hy : y=y' := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hsep)
  rw [hy] at h₁
  exact ⟨add_right_cancel h₁, hy⟩

theorem rational_chord_sq_dvd (p x y : ℤ) (hx : p ∣ x) (hy : p ∣ y) :
    p^2 ∣ x^2-x*y+y^2 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u^2-u*v+v^2, ?_⟩
  rw [hu,hv]
  ring

def eNorm (z : ℤ × ℤ) : ℤ := z.1^2-z.1*z.2+z.2^2

def eMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1-z.2*w.2)

theorem eNorm_eMul (z w : ℤ × ℤ) : eNorm (eMul z w)=eNorm z*eNorm w := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨u,v⟩
  exact W32RowColumn.eisenstein_norm_product x y u v

theorem combined_chord_norm_dvd (h g w : ℤ × ℤ) (P Q : ℤ)
    (hP : eNorm h=P) (hQ : eNorm g=Q) :
    P*Q ∣ eNorm (eMul (eMul h g) w) := by
  refine ⟨eNorm w, ?_⟩
  rw [eNorm_eMul,eNorm_eMul,hP,hQ]

theorem norm_box_capacity (x y a b c : ℤ)
    (hx : x^2 ≤ a^2) (hy : y^2 ≤ b^2) (hxy : (x-y)^2 ≤ c^2) :
    2*(x^2-x*y+y^2) ≤ a^2+b^2+c^2 := by
  calc
    _ = x^2+y^2+(x-y)^2 := by ring
    _ ≤ _ := add_le_add (add_le_add hx hy) hxy

theorem short_oriented_chord (P Q x y : ℤ) (hP : 0<P) (hQ : 0<Q)
    (hd : P*Q ∣ x^2-x*y+y^2) (hs : x^2-x*y+y^2<P*Q) :
    x=0 ∧ y=0 :=
  W32RowColumn.short_common_chord (P*Q) x y (mul_pos hP hQ) hd hs

theorem heavy_classes_obstruction {α β R : Type*}
    (f : α → R) (g : β → R) (ma : α → ℕ) (mb : β → ℕ) (K : ℕ)
    (h : ∀ a b, f a ≠ g b → ma a ≤ K ∧ mb b ≤ K)
    (hp : ∃ a b, f a ≠ g b) :
    (∀ a, ma a ≤ K) ∨ (∀ b, mb b ≤ K) := by
  classical
  by_cases hA : ∀ a, ma a ≤ K
  · exact Or.inl hA
  · right
    push Not at hA
    obtain ⟨a, ha⟩ := hA
    intro b
    by_contra hb
    obtain ⟨x,y,hxy⟩ := hp
    have heA : ∀ v, f a=g v := by
      intro v
      by_contra hne
      exact (not_le_of_gt ha) (h a v hne).1
    have heB : ∀ u, f u=g b := by
      intro u
      by_contra hne
      exact hb (h u b hne).2
    exact hxy ((heB x).trans ((heA b).symm.trans (heA y)))

end W32OrientedCoset

namespace W32OrientedCosetWitness

def A0 : Finset (ℤ × ℤ) := {(-87,-478),(-538,-410),(432,-27),(-19,41),(-470,109),(500,492),(49,560)}
def A1 : Finset (ℤ × ℤ) := {(-219,-630),(-670,-562),(300,-179),(-151,-111),(-602,-43),(368,340),(-83,408)}
def B0 : Finset (ℤ × ℤ) := {(130,-380),(-321,-312),(649,71),(198,139),(-253,207),(717,590),(266,658)}
def B1 : Finset (ℤ × ℤ) := {(-46,-561),(-497,-493),(473,-110),(22,-42),(-429,26),(541,409),(90,477)}
def A : Finset (ℤ × ℤ) := A0 ∪ A1
def B : Finset (ℤ × ℤ) := B0 ∪ B1
def diff (a b : ℤ × ℤ) : ℤ × ℤ := (b.1-a.1,b.2-a.2)
def sq (a b : ℤ × ℤ) : ℤ := W32OrientedCoset.eNorm (diff a b)
def vectors (U V : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (U ×ˢ V).image (fun ab => diff ab.1 ab.2)
def labels (U V : Finset (ℤ × ℤ)) : Finset ℤ :=
  (U ×ˢ V).image (fun ab => sq ab.1 ab.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_palette : A.card=14 ∧ B.card=14 ∧ Disjoint A B ∧ (labels A B).card=76 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem four_coset_norm_injections :
    (vectors A0 B0).card=19 ∧ (labels A0 B0).card=19 ∧
    (vectors A0 B1).card=19 ∧ (labels A0 B1).card=19 ∧
    (vectors A1 B0).card=19 ∧ (labels A1 B0).card=19 ∧
    (vectors A1 B1).card=19 ∧ (labels A1 B1).card=19 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pair_cover :
    (∀ ab ∈ A0 ×ˢ B0, sq ab.1 ab.2 % 7=0) ∧
    (∀ ab ∈ A0 ×ˢ B1, sq ab.1 ab.2 % 13=0) ∧
    (∀ ab ∈ A1 ×ˢ B0, sq ab.1 ab.2 % 43=0) ∧
    (∀ ab ∈ A1 ×ˢ B1, sq ab.1 ab.2 % 61=0) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem primitive :
    (11973:ℤ) ∈ labels A B ∧ (22753:ℤ) ∈ labels A B ∧ Nat.gcd 11973 22753=1 := by decide

end W32OrientedCosetWitness

namespace W32ConjugateOrientation

open W32OrientedCoset

def eAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def eSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def eNeg (z : ℤ × ℤ) : ℤ × ℤ := (-z.1, -z.2)
def eConj (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, -z.2)
def eRot6 (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, z.1)

theorem eNorm_eq_zero_iff (z : ℤ × ℤ) : eNorm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨x, y⟩
  constructor
  · intro h
    have h4 : (2 * x - y) ^ 2 + 3 * y ^ 2 = 0 := by
      simp only [eNorm] at h
      linarith
    have hy : y = 0 := by nlinarith
    have hx : x = 0 := by nlinarith
    exact Prod.ext hx hy
  · intro h
    rw [h]
    simp [eNorm]

theorem eConj_invol (z : ℤ × ℤ) : eConj (eConj z) = z := by
  rcases z with ⟨x, y⟩
  simp only [eConj, Prod.mk.injEq]
  constructor <;> ring

theorem eNorm_eConj (z : ℤ × ℤ) : eNorm (eConj z) = eNorm z := by
  rcases z with ⟨x, y⟩
  simp only [eConj, eNorm]
  ring

theorem eConj_eAdd (z w : ℤ × ℤ) : eConj (eAdd z w) = eAdd (eConj z) (eConj w) := by
  rcases z with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  simp only [eConj, eAdd, Prod.mk.injEq]
  constructor <;> ring

theorem eConj_eMul (z w : ℤ × ℤ) : eConj (eMul z w) = eMul (eConj z) (eConj w) := by
  rcases z with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  simp only [eConj, eMul, Prod.mk.injEq]
  constructor <;> ring

theorem eNorm_eRot6 (z : ℤ × ℤ) : eNorm (eRot6 z) = eNorm z := by
  rcases z with ⟨x, y⟩
  simp only [eRot6, eNorm]
  ring

theorem eRot6_eq_eMul (z : ℤ × ℤ) : eRot6 z = eMul (1, 1) z := by
  rcases z with ⟨x, y⟩
  simp only [eRot6, eMul, Prod.mk.injEq]
  constructor <;> ring

theorem eRot6_eAdd (z w : ℤ × ℤ) : eRot6 (eAdd z w) = eAdd (eRot6 z) (eRot6 w) := by
  rcases z with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  simp only [eRot6, eAdd, Prod.mk.injEq]
  constructor <;> ring

theorem eRot6_eSub (z w : ℤ × ℤ) : eRot6 (eSub z w) = eSub (eRot6 z) (eRot6 w) := by
  rcases z with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  simp only [eRot6, eSub, Prod.mk.injEq]
  constructor <;> ring

theorem eRot6_eMul (z w : ℤ × ℤ) : eRot6 (eMul z w) = eMul z (eRot6 w) := by
  rcases z with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  simp only [eRot6, eMul, Prod.mk.injEq]
  constructor <;> ring

theorem eRot6_pow3_eq_neg (z : ℤ × ℤ) : eRot6^[3] z = eNeg z := by
  rcases z with ⟨x, y⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, eRot6, eNeg, Prod.mk.injEq]
  constructor <;> ring

theorem eRot6_pow6 (z : ℤ × ℤ) : eRot6^[6] z = z := by
  rcases z with ⟨x, y⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, eRot6, Prod.mk.injEq]
  constructor <;> ring

theorem eNorm_eRot6_iter (k : ℕ) (z : ℤ × ℤ) : eNorm (eRot6^[k] z) = eNorm z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', eNorm_eRot6, ih]

theorem eRot6_iter_eAdd (k : ℕ) (z w : ℤ × ℤ) :
    eRot6^[k] (eAdd z w) = eAdd (eRot6^[k] z) (eRot6^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, eRot6_eAdd,
      ← Function.iterate_succ_apply', ← Function.iterate_succ_apply']

theorem eRot6_iter_eMul (k : ℕ) (z w : ℤ × ℤ) :
    eRot6^[k] (eMul z w) = eMul z (eRot6^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, eRot6_eMul, ← Function.iterate_succ_apply']

theorem eAdd_eSub_cancel_left (a b c : ℤ × ℤ) :
    eSub (eAdd a b) (eAdd a c) = eSub b c := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  rcases c with ⟨p, q⟩
  simp only [eSub, eAdd, Prod.mk.injEq]
  constructor <;> ring

theorem eSub_eMul_left (a b c : ℤ × ℤ) :
    eSub (eMul a b) (eMul a c) = eMul a (eSub b c) := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  rcases c with ⟨p, q⟩
  simp only [eSub, eMul, Prod.mk.injEq]
  constructor <;> ring

theorem eAdd_eMul_left (a b c : ℤ × ℤ) :
    eAdd (eMul a b) (eMul a c) = eMul a (eAdd b c) := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  rcases c with ⟨p, q⟩
  simp only [eAdd, eMul, Prod.mk.injEq]
  constructor <;> ring

theorem eNorm_conjugate_flip (p1 p2 w : ℤ × ℤ) :
    eNorm (eMul (eMul p1 p2) w) = eNorm (eMul (eMul p1 (eConj p2)) w) := by
  rw [eNorm_eMul, eNorm_eMul, eNorm_eMul, eNorm_eMul, eNorm_eConj]

theorem non_sign_conjugate_collision (p1 p2 w : ℤ × ℤ)
    (hp1 : eNorm p1 ≠ 0) (hw : eNorm w ≠ 0)
    (hsplit : p2.2 ≠ 0) (hinert : 2 * p2.1 ≠ p2.2) :
    eNorm (eMul (eMul p1 p2) w) = eNorm (eMul (eMul p1 (eConj p2)) w) ∧
    eMul (eMul p1 p2) w ≠ eMul (eMul p1 (eConj p2)) w ∧
    eMul (eMul p1 p2) w ≠ eNeg (eMul (eMul p1 (eConj p2)) w) := by
  refine ⟨eNorm_conjugate_flip p1 p2 w, ?_, ?_⟩
  · intro heq
    have hsub : eSub (eMul w (eMul p1 p2)) (eMul w (eMul p1 (eConj p2))) = (0, 0) := by
      have hcomm : ∀ a b : ℤ × ℤ, eMul a b = eMul b a := by
        intro a b; rcases a with ⟨x, y⟩; rcases b with ⟨u, v⟩
        simp only [eMul, Prod.mk.injEq]; constructor <;> ring
      rw [hcomm w _, hcomm w _, heq]
      rcases eMul (eMul p1 (eConj p2)) w with ⟨x, y⟩
      simp only [eSub, Prod.mk.injEq]; constructor <;> ring
    rw [eSub_eMul_left, eSub_eMul_left] at hsub
    have hnorm : eNorm w * (eNorm p1 * eNorm (eSub p2 (eConj p2))) = 0 := by
      rw [← eNorm_eMul, ← eNorm_eMul, hsub]; simp [eNorm]
    have hdiff0 : eNorm (eSub p2 (eConj p2)) = 0 := by
      rcases mul_eq_zero.mp hnorm with h1 | h2
      · exact absurd h1 hw
      · rcases mul_eq_zero.mp h2 with h3 | h4
        · exact absurd h3 hp1
        · exact h4
    have hpair := (eNorm_eq_zero_iff _).mp hdiff0
    rcases p2 with ⟨x, y⟩
    simp only [eSub, eConj, Prod.mk.injEq] at hpair
    exact hsplit (by linarith)
  · intro heq
    have hadd : eAdd (eMul w (eMul p1 p2)) (eMul w (eMul p1 (eConj p2))) = (0, 0) := by
      have hcomm : ∀ a b : ℤ × ℤ, eMul a b = eMul b a := by
        intro a b; rcases a with ⟨x, y⟩; rcases b with ⟨u, v⟩
        simp only [eMul, Prod.mk.injEq]; constructor <;> ring
      rw [hcomm w _, hcomm w _, heq]
      rcases eMul (eMul p1 (eConj p2)) w with ⟨x, y⟩
      simp only [eAdd, eNeg, Prod.mk.injEq]; constructor <;> ring
    rw [eAdd_eMul_left, eAdd_eMul_left] at hadd
    have hnorm : eNorm w * (eNorm p1 * eNorm (eAdd p2 (eConj p2))) = 0 := by
      rw [← eNorm_eMul, ← eNorm_eMul, hadd]; simp [eNorm]
    have hsum0 : eNorm (eAdd p2 (eConj p2)) = 0 := by
      rcases mul_eq_zero.mp hnorm with h1 | h2
      · exact absurd h1 hw
      · rcases mul_eq_zero.mp h2 with h3 | h4
        · exact absurd h3 hp1
        · exact h4
    have hpair := (eNorm_eq_zero_iff _).mp hsum0
    rcases p2 with ⟨x, y⟩
    simp only [eAdd, eConj, Prod.mk.injEq] at hpair
    exact hinert (by linarith)

theorem unit_orbit_coset_diff (k : ℕ) (δ δ' h w w' : ℤ × ℤ)
    (hrot : eRot6^[k] δ' = δ) :
    eSub (eAdd δ (eMul h w)) (eRot6^[k] (eAdd δ' (eMul h w'))) =
      eMul h (eSub w (eRot6^[k] w')) := by
  rw [eRot6_iter_eAdd, hrot, eRot6_iter_eMul, eAdd_eSub_cancel_left, eSub_eMul_left]

theorem unit_orbit_chord_norm_dvd (k : ℕ) (δ δ' h w w' : ℤ × ℤ) (P : ℤ)
    (hrot : eRot6^[k] δ' = δ) (hP : eNorm h = P) :
    P ∣ eNorm (eSub (eAdd δ (eMul h w)) (eRot6^[k] (eAdd δ' (eMul h w')))) := by
  rw [unit_orbit_coset_diff k δ δ' h w w' hrot, eNorm_eMul, hP]
  exact dvd_mul_right P _

theorem conjugate_shift_residual (δ h w w' : ℤ × ℤ) :
    eSub (eAdd δ (eMul h w)) (eConj (eAdd (eConj δ) (eMul h w'))) =
      eSub (eMul h w) (eMul (eConj h) (eConj w')) := by
  rw [eConj_eAdd, eConj_invol, eConj_eMul, eAdd_eSub_cancel_left]

end W32ConjugateOrientation

namespace W32UnitOrbitCosetWitness

open W32OrientedCoset W32ConjugateOrientation

def A : Finset (ℤ × ℤ) :=
  {(-2, -2), (-2, 0), (-1, -1), (-1, 0), (0, -2), (0, -1),
   (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)}

def B : Finset (ℤ × ℤ) :=
  {(-4, -1), (-3, -4), (-3, -1), (-2, -3), (-1, 2), (-1, 3),
   (1, -3), (1, -2), (2, 3), (3, 1), (3, 4), (4, 1)}

def vectors : Finset (ℤ × ℤ) :=
  (A ×ˢ B).image (fun ab => eSub ab.2 ab.1)

def labels : Finset ℤ :=
  (A ×ˢ B).image (fun ab => eNorm (eSub ab.2 ab.1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_compression :
    A.card = 12 ∧ B.card = 12 ∧ Disjoint A B ∧
    vectors.card = 96 ∧ labels.card = 12 ∧
    (1 : ℤ) ∈ labels ∧ (3 : ℤ) ∈ labels ∧ Nat.gcd 1 3 = 1 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem conjugate_non_sign_pair :
    eNorm (eMul (3, 1) (4, 1)) = 91 ∧
    eNorm (eMul (3, 1) (eConj (4, 1))) = 91 ∧
    eMul (3, 1) (4, 1) ≠ eMul (3, 1) (eConj (4, 1)) ∧
    eMul (3, 1) (4, 1) ≠ eNeg (eMul (3, 1) (eConj (4, 1))) := by decide

end W32UnitOrbitCosetWitness
