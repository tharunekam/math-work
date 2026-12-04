/- SPDX-License-Identifier: Apache-2.0 -/
import W19CodegreeFans
import W19DiagonalSuborders

/-! Simultaneous growth of common-neighbor counts on one full suborder.
With the individual-neighborhood normalization, the intermediate vertices
for each fixed center also lie below a single fixed ordinal cutoff. -/
namespace W19EventualFans
open Ordinal Set W19OmegaRows W19CodegreeFans

private theorem countCarrier : Countable Carrier := inferInstanceAs (Countable (Σ n : ℕ, Nest ℕ n))
private theorem noMaxCarrier : NoMaxOrder Carrier := by
  apply isSuccPrelimit_type_lt_iff.mp
  rw [carrier_type]
  exact (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit

theorem simultaneous (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (S : Set Carrier) (hS : typeLT S = target)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) :
    ∃ U ⊆ S, typeLT U = target ∧ ∀ v ∈ U, ∀ k : ℕ, ∃ z ∈ U,
      ∀ y ∈ U, z < y → v ≠ y ∧ Nonempty (Fin k ↪ Common g S v y) := by
  classical
  have : Countable Carrier := countCarrier
  have : NoMaxOrder Carrier := noMaxCarrier
  have : Nonempty Carrier := ⟨row 0 0⟩
  obtain ⟨W,hWS,hW,fan⟩ := dense_fans g tri S hS noFull
  have : Nonempty W := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hW]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨test,surj⟩ := exists_surjective_nat (W × ℕ)
  let Q := {R : Set Carrier // R ⊆ W ∧ typeLT R = target}
  have next (n : ℕ) (q : Q) := fan (test n).1.val (test n).1.property (test n).2
    q.val q.property.1 q.property.2
  choose nextSet hsub hfull hmiss hmany using next
  let advance (n : ℕ) (q : Q) : Q :=
    ⟨nextSet n q,(hsub n q).trans q.property.1,hfull n q⟩
  let q : ℕ → Q := Nat.rec ⟨W,Set.Subset.rfl,hW⟩ advance
  have dec : Antitone (fun n => (q n).val) :=
    antitone_nat_of_succ_le (fun n => hsub n (q n))
  obtain ⟨U,hUW,hU,eventual⟩ := W19DiagonalSuborders.diagonal carrier_type
    (fun n => (q n).val) dec (fun n => (q n).property.2)
  refine ⟨U,hUW.trans hWS,hU,?_⟩
  intro v hv k
  obtain ⟨n,hn⟩ := surj (⟨v,hUW hv⟩,k)
  obtain ⟨z,hz,hafter⟩ := eventual (n+1)
  refine ⟨z,hz,?_⟩
  intro y hy hzy
  have inNext := hafter y hy hzy
  have miss := hmiss n (q n)
  have many := hmany n (q n) y inNext
  rw [hn] at miss many
  exact ⟨fun eq => miss (eq ▸ inNext),many⟩

/-- Every center has a fixed window containing all its neighbors in R.
Nonetheless, on one full U the number of common neighbors in this window
grows beyond every finite threshold along the order tail. -/
theorem bounded_witnesses (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (noFull : ∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target)
    (S : Set Carrier) (hS : typeLT S = target) :
    ∃ R ⊆ S, ∃ U ⊆ R, typeLT U = target ∧ typeLT R = target ∧
      ∀ v ∈ U, ∃ b ∈ R, (∀ p ∈ R, g.Adj v p → p ≤ b) ∧
        ∀ k : ℕ, ∃ z ∈ U, ∀ y ∈ U, z < y →
          Nonempty (Fin k ↪ Common g (R ∩ Set.Iic b) v y) := by
  have : Countable Carrier := countCarrier
  have : NoMaxOrder Carrier := noMaxCarrier
  have : Nonempty Carrier := ⟨row 0 0⟩
  obtain ⟨R,hRS,hR,cut⟩ := W19NeighborhoodPruning.locally_bounded_full_copy
    carrier_type g tri noFull S hS
  obtain ⟨U,hUR,hU,fan⟩ := simultaneous g tri R hR (fun I _ => noFull I)
  refine ⟨R,hRS,U,hUR,hU,hR,?_⟩
  intro v hv
  obtain ⟨b,hb,hcut⟩ := cut v
  have bound (p : Carrier) (hp : p ∈ R) (adj : g.Adj v p) : p ≤ b :=
    le_of_not_gt (fun h => hcut p hp h adj)
  refine ⟨b,hb,bound,?_⟩
  intro k
  obtain ⟨z,hz,hy⟩ := fan v hv k
  refine ⟨z,hz,?_⟩
  intro y hyU hzy
  obtain ⟨f⟩ := (hy y hyU hzy).2
  let lift (w : Common g R v y) : Common g (R ∩ Set.Iic b) v y :=
    ⟨w.val,⟨w.property.1,bound w.val w.property.1 w.property.2.1⟩,w.property.2⟩
  exact ⟨f.trans ⟨lift,fun _ _ e => Subtype.ext (congrArg (fun w : Common g (R ∩ Set.Iic b) v y => w.val) e)⟩⟩

end W19EventualFans
