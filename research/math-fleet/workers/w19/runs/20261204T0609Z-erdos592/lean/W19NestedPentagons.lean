/- SPDX-License-Identifier: Apache-2.0
Countably many compatible pentagon constraints with full order type at every finite stage.
-/
import W19PrincipalPentagons
namespace W19NestedPentagons
open Ordinal Set
universe u
noncomputable section
variable {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
def Opposite (G : SimpleGraph V) (S : Set V) (a b y : V) : Prop :=
  ∃ f : (SimpleGraph.cycleGraph 5) ↪g G, f 0=a ∧ f 1=b ∧ f 3=y ∧ Set.range f⊆S

theorem tower {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ))
    (G : SimpleGraph V) (free : G.CliqueFree 3) (S : Set V) (full : typeLT S=typeLT V)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) (floor : ℕ→V) :
    ∃ (U : ℕ→Set V) (a b : ℕ→V),U 0=S ∧ Antitone U ∧ (∀ n,typeLT (U n)=typeLT V) ∧
      (∀ n,a n∈U n ∧ b n∈U n ∧ G.Adj (a n) (b n)) ∧
      ∀ i j,i<j → ∀ y∈U j,max (floor i) (max (a i) (b i))<y ∧ Opposite G (U i) (a i) (b i) y := by
  classical
  let : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  let D := {U : Set V // U⊆S ∧ typeLT U=typeLT V}
  have step (n : ℕ) (U : D) : ∃ a b : V,a∈U.val ∧ b∈U.val ∧ G.Adj a b ∧
      ∃ T : D,T.val⊆U.val ∧ ∀ y∈T.val,max (floor n) (max a b)<y ∧ Opposite G U.val a b y := by
    obtain ⟨W,wu,hw,all⟩ := W19PrincipalPentagons.centers nz hV G free U.val U.property.2
      (fun I iu => no I (iu.trans U.property.1))
    have edge : ∃ a∈W,∃ b∈W,G.Adj a b := by
      by_contra! missing
      exact no W (wu.trans U.property.1) (fun a ha b hb _ => missing a ha b hb) hw
    obtain ⟨a,ha,b,hb,ab⟩ := edge
    obtain ⟨T,tu,ht,opp⟩ := all a ha b hb ab
    let z := max (floor n) (max a b)
    have tail := W19NeighborhoodPruning.delete_small hV T (ht.trans hV) (Iic z)
      ((W19NeighborhoodPruning.bounded_prefix_small z).trans_eq hV)
    refine ⟨a,b,wu ha,wu hb,ab,⟨T \ Iic z,fun _ h => U.property.1 (tu h.1),tail.trans hV.symm⟩,
      fun _ h => tu h.1,fun y hy => ⟨lt_of_not_ge hy.2,opp y hy.1⟩⟩
  choose a b ha hb edge stepSet sub good using step
  let us : ℕ→D := Nat.rec (⟨S,Subset.rfl,full⟩ : D) stepSet
  let U (n : ℕ) : Set V := (us n).val
  have one (n : ℕ) : U (n+1) ⊆ U n := sub n (us n)
  have mono : Antitone U := antitone_nat_of_succ_le one
  refine ⟨U,fun n => a n (us n),fun n => b n (us n),rfl,mono,fun n => (us n).property.2,
    fun n => ⟨ha n (us n),hb n (us n),edge n (us n)⟩,?_⟩
  intro i j h y hy
  exact good i (us i) y (mono (Nat.succ_le_of_lt h) hy)
end
end W19NestedPentagons
