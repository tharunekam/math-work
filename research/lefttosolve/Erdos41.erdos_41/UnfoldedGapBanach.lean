module
prelude
public import UnfoldedMixedShellCharge
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Erdos41.UnfoldedGapBanach

/-- All positive differences between two sites of the original set. -/
def positiveGaps (A : Set Nat) : Set Nat :=
  {d | 0 < d ∧ ∃ z ∈ A, z + d ∈ A}

/-- Both the anchor interval and the gap interval may start arbitrarily far out. -/
theorem packing (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T G : Finset Nat) (L h K H : Nat) (z : Nat → Nat)
    (anchors : ∀ x ∈ T, x ∈ A ∧ L ≤ x ∧ x ≤ L + h)
    (gaps : ∀ d ∈ G, 0 < d ∧ K ≤ d ∧ d ≤ K + H ∧ z d ∈ A ∧ z d + d ∈ A) :
    (T.card - 1) * G.card ≤ 2 * (h + H + 1) := by
  classical
  let D := G.sigma fun d => T.erase (z d)
  let F (v : (d : Nat) × Nat) : Bool × Nat :=
    (decide (v.2 ≤ z v.1 + v.1), v.2 + v.1 - (L + K))
  have data {d x : Nat} (e : Sigma.mk d x ∈ D) :
      d ∈ G ∧ x ≠ z d ∧ x ∈ T := by
    obtain ⟨hd,hx⟩ := Finset.mem_sigma.mp e
    exact ⟨hd,Finset.mem_erase.mp hx⟩
  have maps : Set.MapsTo F (D : Set _) (↑((Finset.univ : Finset Bool) ×ˢ
      Finset.range (h+H+1) : Finset (Bool × Nat)) : Set _) := by
    rintro ⟨d,x⟩ hx
    obtain ⟨hd,_,ht⟩ := data hx
    obtain ⟨_,hxl,hxu⟩ := anchors x ht
    obtain ⟨_,hdl,hdu,_,_⟩ := gaps d hd
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    change x + d - (L + K) < h + H + 1
    omega
  have inj : Set.InjOn F (D : Set _) := by
    rintro ⟨d,x⟩ hx ⟨e,y⟩ hy eq
    obtain ⟨hd,hxz,ht⟩ := data hx
    obtain ⟨he,_,hu⟩ := data hy
    obtain ⟨hxa,hxl,_⟩ := anchors x ht
    obtain ⟨hya,hyl,_⟩ := anchors y hu
    obtain ⟨hdpos,hdl,_,hza,hzb⟩ := gaps d hd
    obtain ⟨_,hel,_,hwa,hwb⟩ := gaps e he
    have side := congrArg Prod.fst eq
    change decide (x ≤ z d + d) = decide (y ≤ z e + e) at side
    have value := congrArg Prod.snd eq
    change x + d - (L + K) = y + e - (L + K) at value
    have recovered := MixedShellCharge.marked (UnfoldedMixedShellCharge.unique A B)
      hxa hzb hya hwb hza hwa hxz.symm (by omega)
      (by omega) side
    obtain ⟨xy,hi,lo⟩ := recovered
    have de : d = e := by omega
    subst e
    subst y
    rfl
  have cap := Finset.card_le_card_of_injOn F maps inj
  have sizes := Finset.sum_le_sum (s := G) (fun (d : Nat) _ =>
    (Finset.pred_card_le_card_erase : T.card - 1 ≤ (T.erase (z d)).card))
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] at sizes
  apply sizes.trans
  simpa [D, Finset.card_sigma] using cap

/-- The positive gap set of every infinite B₃ set has zero upper Banach density. -/
theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (inf : A.Infinite) :
    ∀ p : Nat, ∃ N₀ : Nat, ∀ H, N₀ ≤ H → ∀ K,
      p * (positiveGaps A ∩ Set.Icc K (K+H)).ncard ≤ H := by
  classical
  intro p
  obtain ⟨T,hT,size⟩ := inf.exists_subset_card_eq (4*p+1)
  let h := T.sup id
  refine ⟨h+1, ?_⟩
  intro H hH K
  let G := (Finset.Icc K (K+H)).filter (fun d => d ∈ positiveGaps A)
  have witness (d : Nat) (hd : d ∈ G) : ∃ z ∈ A, z + d ∈ A :=
    (Finset.mem_filter.mp hd).2.2
  let z (d : Nat) := if hd : d ∈ G then (witness d hd).choose else 0
  have zs (d : Nat) (hd : d ∈ G) : z d ∈ A ∧ z d + d ∈ A := by
    simpa only [z,dif_pos hd] using (witness d hd).choose_spec
  have fin := packing A B T G 0 h K H z (by
    intro x hx
    refine ⟨hT hx,Nat.zero_le _,?_⟩
    simpa [h] using (Finset.le_sup (f := id) hx)) (by
    intro d hd
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    exact ⟨hg.1,hlo,hhi,zs d hd⟩)
  rw [size, Nat.add_sub_cancel, Nat.mul_assoc] at fin
  have eq : (G : Set Nat) = positiveGaps A ∩ Set.Icc K (K+H) := by
    ext d
    simp [G, and_comm]
  rw [← eq, Set.ncard_coe_finset]
  omega

end Erdos41.UnfoldedGapBanach
#print axioms Erdos41.UnfoldedGapBanach.packing
#print axioms Erdos41.UnfoldedGapBanach.zero
