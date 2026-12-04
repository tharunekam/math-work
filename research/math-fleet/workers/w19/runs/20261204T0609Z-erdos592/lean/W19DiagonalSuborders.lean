/- SPDX-License-Identifier: Apache-2.0
A decreasing sequence of full suborders in a countable limit omega-power
has a full diagonal suborder eventually included in each member.
-/
import W19NeighborhoodFusion
namespace W19DiagonalSuborders
open Ordinal Set W19NeighborhoodPruning
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V] [Countable V] [Nonempty V]

theorem diagonal {a : Ordinal.{u}} (hV : typeLT V = ω^a)
    (T : ℕ → Set V) (decrease : Antitone T) (large : ∀ n, typeLT (T n)=ω^a) :
    ∃ W ⊆ T 0, typeLT W=ω^a ∧ ∀ n, ∃ z∈W, ∀ y∈W, z<y → y∈T n := by
  classical
  obtain ⟨v,vs⟩ := exists_surjective_nat V
  let θ (n : Nat) := typein ((· < ·) : V → V → Prop) (v n)
  let R (n : Nat) (z : V) : Set V := T n \ Set.Iic z
  have rFull (n : Nat) (z : V) : typeLT (R n z) = ω^a :=
    delete_small hV (T n) (large n) (Set.Iic z) ((bounded_prefix_small z).trans_eq hV)
  have next (n : Nat) (z : V) : ∃ z' : V, z < z' ∧ θ n ≤ typeLT (R n z ∩ Set.Iio z' : Set V) := by
    have ht : θ n < typeLT (R n z) := by
      rw [rFull,← hV]
      exact typein_lt_type _ _
    obtain ⟨w, hw, hθ⟩ := block_cut (R n z) ht
    exact ⟨w, lt_of_not_ge hw.2, hθ⟩
  choose rise hlt hmass using next
  let cut : Nat → V := Nat.rec (v 0) (fun n z => rise n z)
  have asc : StrictMono cut := strictMono_nat_of_lt_succ (fun n => hlt n (cut n))
  let B (n : Nat) := R n (cut n) ∩ Set.Iio (cut (n+1))
  let W := ⋃ n, B n
  have blockLe (n : Nat) : θ n ≤ typeLT W := by
    have hm : θ n ≤ typeLT (B n) := hmass n (cut n)
    let emb (x : B n) : W := ⟨x.val,Set.mem_iUnion.mpr ⟨n,x.property⟩⟩
    exact hm.trans (monoBound emb (fun _ _ h => h))
  have full : typeLT W = ω^a := by
    apply le_antisymm ((type_set_le W).trans hV.le)
    by_contra! low
    obtain ⟨w,hw⟩ := typein_surj ((· < ·) : V → V → Prop) (low.trans_eq hV.symm)
    obtain ⟨w',hw'⟩ := exists_gt w
    obtain ⟨i,he⟩ := vs w'
    have hθ : typein ((· < ·) : V → V → Prop) w' ≤ typeLT W := by
      simpa only [θ,he] using blockLe i
    exact (not_lt_of_ge hθ) (hw ▸ (typein_lt_typein _).mpr hw')
  have incl : W ⊆ T 0 := by
    intro x hx
    obtain ⟨n,hnx⟩ := Set.mem_iUnion.mp hx
    exact decrease (Nat.zero_le n) hnx.1.1
  refine ⟨W,incl,full,?_⟩
  intro n
  have above : ∃ z ∈ W, cut (n+1) < z := by
    by_contra! h
    let f (x : W) : Set.Iic (cut (n+1)) := ⟨x.val,h x.val x.property⟩
    have hb := (monoBound f (fun _ _ h => h)).trans_lt (bounded_prefix_small _)
    rw [full,hV] at hb
    exact lt_irrefl _ hb
  obtain ⟨z,hz,hz'⟩ := above
  refine ⟨z,hz,?_⟩
  intro y hy hzy
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
  have hnk : n < k := by
    by_contra! h
    have hb : y < cut (k+1) := hk.2
    have hc : cut (k+1) ≤ cut (n+1) := asc.monotone (Nat.succ_le_succ h)
    exact lt_irrefl _ ((hz'.trans hzy).trans_le (hb.le.trans hc))
  exact decrease hnk.le hk.1.1
end W19DiagonalSuborders
