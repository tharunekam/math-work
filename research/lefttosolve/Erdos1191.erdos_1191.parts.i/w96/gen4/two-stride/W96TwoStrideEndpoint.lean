import W96AffineSlope
import W96FieldPairs
import FormalConjectures.ErdosProblems.«329»

/-!
# A pair of dense Sidon blocks at steps one and the square root of the length

Ruzsa's CRT block and its cardinality argument use the formalization by @ldy985
and the filter proof by @Vigants (canonical Erdős 329, blob 1b8e0283). Here the
statement retains the injectivity and missing residue needed for the second block.
-/

namespace W96TwoStrideEndpoint

open Finset W96AffineSlope

/-- A Ruzsa block retains its distinct nonzero residues modulo the prime. -/
theorem residue_block (p : ℕ) (hp : p.Prime) :
    ∃ B : Finset ℕ, B ⊆ range (p * (p - 1)) ∧ IsSidon (B : Set ℕ) ∧
      B.card = p - 1 ∧ Set.InjOn (fun x : ℕ => x % p) (B : Set ℕ) ∧
      ∀ x ∈ B, x % p ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have co := (Nat.coprime_self_sub_right hp.one_lt.le).2 (Nat.coprime_one_right p)
  let B := (range (p * (p - 1))).filter fun x : ℕ => (x : ZMod p) = ↑(g ^ x)
  have label (x : ℕ) (hx : x ∈ B) : (x : ZMod p) = ↑(g ^ x) := (mem_filter.mp hx).2
  have key (x : ℕ) (hx : x ∈ B) (y : ℕ) (hy : y ∈ B) (e : (x : ZMod p) = y) :
      x = y := by
    simp only [B, mem_filter, mem_range] at hx hy
    exact ((Nat.modEq_and_modEq_iff_modEq_mul co).1
      ⟨(ZMod.natCast_eq_natCast_iff _ _ _).1 e,
       by rw [← hg]; exact pow_eq_pow_iff_modEq.1 (Units.ext (hx.2.symm.trans (e.trans hy.2)))⟩
      ).eq_of_lt_of_lt hx.1 hy.1
  have inj : Set.InjOn (fun x : ℕ => x % p) (B : Set ℕ) :=
    fun x hx y hy e => key x hx y hy ((ZMod.natCast_eq_natCast_iff _ _ _).2 e)
  have nz (x : ℕ) (hx : x ∈ B) : x % p ≠ 0 := by
    intro e
    have h : Nat.ModEq p x 0 := by simpa only [Nat.ModEq, Nat.zero_mod] using e
    have bad : (x : ZMod p) = ((0 : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    rw [label x hx, Nat.cast_zero] at bad
    exact (g ^ x).ne_zero bad
  have lower : p - 1 ≤ B.card := by
    simpa using card_le_card_of_injOn (fun i => (Nat.chineseRemainder co (g^i).1.val i : ℕ))
      (s := range (p-1)) (t := B) (fun i _ => by
        have h := (Nat.chineseRemainder co (g^i).1.val i).2
        simp only [B, coe_filter, Set.mem_ofPred_eq, mem_range]
        refine ⟨Nat.chineseRemainder_lt_mul co _ _ hp.ne_zero (by have := hp.two_le; omega), ?_⟩
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h.1, ZMod.natCast_zmod_val]
        exact congrArg _ (pow_eq_pow_iff_modEq.2 (by rw [hg]; exact h.2.symm)))
      fun i hi j hj e => Nat.ModEq.eq_of_lt_of_lt (((Nat.chineseRemainder co _ i).2.2.symm.trans
        (congrArg (· % (p-1)) e)).trans (Nat.chineseRemainder co _ j).2.2)
          (by simpa using hi) (by simpa using hj)
  have upper : B.card ≤ p - 1 := by
    calc
      _ ≤ ((range p).erase 0).card := card_le_card_of_injOn (fun x : ℕ => x % p)
        (fun x hx => mem_erase.mpr ⟨nz x hx, mem_range.mpr (Nat.mod_lt x hp.pos)⟩) inj
      _ = p - 1 := by rw [card_erase_of_mem (mem_range.mpr hp.pos), card_range]
  refine ⟨B, filter_subset _ _, ?_, upper.antisymm lower, inj, nz⟩
  refine W96FieldPairs.sidon_of_sum_product_decoders (B : Set ℕ) (fun x => (x : ZMod p))
    (fun s => (s : ZMod p)) (fun s => ↑(g ^ s)) (fun x hx y hy e => key x hx y hy e)
    (fun x _ y _ => Nat.cast_add x y) ?_
  intro x hx y hy
  rw [label x hx, label y hy, pow_add, Units.val_mul]

/-- At length p² an interval and a progression of step p can simultaneously
carry p−1 marks each. The whole finite union is Sidon. -/
theorem prime_endpoint (p : ℕ) (hp : p.Prime) :
    ∃ (B : Finset ℕ) (c : ℕ), B ⊆ range (p^2) ∧ B.card = p - 1 ∧
      2*p^2 < c ∧ Disjoint B (B.image (aff p c)) ∧
      (B.image (aff p c)).card = p - 1 ∧
      IsSidon ((B ∪ B.image (aff p c) : Finset ℕ) : Set ℕ) := by
  obtain ⟨B, small, sidon, count, inj, _⟩ := residue_block p hp
  have bounds : B ⊆ range (p^2) := fun x hx => mem_range.mpr
    ((mem_range.mp (small hx)).trans_le (by rw [sq]; exact Nat.mul_le_mul_left p (Nat.sub_le _ _)))
  have eligible : Eligible B p := by
    refine ⟨by rw [count]; have := hp.pos; omega, ?_⟩
    intro d hd hdvd
    obtain ⟨x, hx, y, hy, xy, rfl⟩ := W96FiniteDeletion.mem_positiveGaps.mp hd
    have e : Nat.ModEq p x y := (Nat.modEq_iff_dvd' xy.le).2 hdvd
    exact xy.ne (inj hx hy e)
  obtain ⟨_, c, large, universal⟩ := (admissible_iff B sidon
    (fun x hx => (mem_range.mp (bounds hx)).le)).mpr eligible
  have dis : Disjoint B (B.image (aff p c)) := by
    apply Finset.disjoint_left.mpr
    intro x hx him
    obtain ⟨y, _, rfl⟩ := mem_image.mp him
    have h := mem_range.mp (bounds hx)
    change p*y+c < p^2 at h
    omega
  have affine_inj : Function.Injective (aff p c) := by
    intro x y e
    change p*x+c = p*y+c at e
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel e)
  refine ⟨B, c, bounds, count, large, dis, ?_, ?_⟩
  · rw [card_image_of_injective _ affine_inj, count]
  · simpa only [coe_union, coe_image] using universal (B : Set ℕ) sidon

/-- Attach a translated finite ruler to any previous prefix, with at most one
deleted mark per positive old difference. This is the classical deletion step. -/
theorem attach_after_deletion (F G : Finset ℕ) (sidF : IsSidon (F : Set ℕ))
    (sidG : IsSidon (G : Set ℕ)) {B W u : ℕ}
    (old : ∀ x ∈ F, x ≤ B) (incoming : ∀ x ∈ G, x ≤ W)
    (far : 2*B < u) (space : B+W < u) :
    ∃ R ⊆ G, R.card ≤ F.card.choose 2 ∧
      IsSidon ((F : Set ℕ) ∪ ((fun x : ℕ => u+x) '' ((G : Set ℕ) \ (R : Set ℕ)))) := by
  obtain ⟨R, sub, size, separated⟩ := W96FiniteDeletion.delete_for_prefix sidG F
  let T := (fun x : ℕ => u+x) '' ((G : Set ℕ) \ (R : Set ℕ))
  have shifted : IsSidon T := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ he
    change (u+a)+(u+c) = (u+b)+(u+d) at he
    rcases sidG a ha.1 b hb.1 c hc.1 d hd.1 (by omega) with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨congrArg (u+·) h, congrArg (u+·) k⟩
    · exact Or.inr ⟨congrArg (u+·) h, congrArg (u+·) k⟩
  refine ⟨R, sub, size.trans (W96FiniteDeletion.card_positiveGaps_le F), ?_⟩
  refine W96SidonExtension.sidon_union_window (T := T) sidF shifted old ?_ far space ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (incoming x hx.1) u⟩
  · intro a ha b hb x hx y hy ab xy eqn
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    change u+v < u+w at xy
    change b-a = (u+w)-(u+v) at eqn
    exact separated a ha b hb v hv.1 w hw ab (by omega) (by omega)

end W96TwoStrideEndpoint

