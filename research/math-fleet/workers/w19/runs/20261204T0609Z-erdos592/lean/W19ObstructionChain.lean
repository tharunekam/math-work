/- SPDX-License-Identifier: Apache-2.0
An exact well-founded obstruction for the first transfinite one-summand
case. Its nodes are actual bounded independent subsets of the carrier.
-/
import W19BoundedDiagonal
namespace W19ObstructionChain
open Ordinal Set W19OmegaRows
noncomputable section
structure Stage (g : SimpleGraph Carrier) where
  n : ℕ
  points : Set Carrier
  indep : g.IsIndepSet points
  bounded : ∃ k : ℕ, ∀ x ∈ points, height x < k
  mass : rank n ≤ typeLT points

def Extends {g : SimpleGraph Carrier} (later earlier : Stage g) : Prop :=
  earlier.n < later.n ∧ earlier.points ⊆ later.points

private theorem monoHeight : Monotone (height : Carrier → ℕ) := by
  intro x y h
  rcases Sigma.Lex.le_def.mp h with h|⟨h,_⟩
  · exact h.le
  · exact h.le

private theorem norm : Order.IsNormal (fun b : Ordinal.{0} => (ω : Ordinal) ^ ((ω : Ordinal) ^ b)) :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)

theorem chain_of_full (g : SimpleGraph Carrier) (S : Set Carrier)
    (ind : g.IsIndepSet S) (hs : typeLT S = target) :
    ∃ stages : ℕ → Stage g, ∀ n, Extends (stages (n+1)) (stages n) := by
  have pick (n : ℕ) := Ordinal.typein_surj ((· < ·) : S → S → Prop)
    (show rank n < typeLT S from (norm.strictMono (Ordinal.natCast_lt_omega0 n)).trans_eq hs.symm)
  choose z hz using pick
  let points (n : ℕ) := {x : Carrier | x ∈ S ∧ x < (z n).1}
  have mass (n : ℕ) : rank n ≤ typeLT (points n) := by
    let f (x : Set.Iio (z n)) : points n := ⟨x.1.1,x.1.2,x.2⟩
    exact (((Ordinal.type_Iio_lt (z n)).trans (hz n)).ge).trans
      (W19NeighborhoodPruning.monoBound f (fun _ _ h => h))
  have hzmono : StrictMono z := fun i j hij => (Ordinal.typein_lt_typein _).mp
    (by rw [hz,hz]; exact norm.strictMono (Nat.cast_lt.mpr hij))
  let stage (n : ℕ) : Stage g :=
    { n := n, points := points n, mass := mass n
      bounded := ⟨height (z n).1+1,fun _ hx => Nat.lt_succ_of_le (monoHeight hx.2.le)⟩
      indep := by intro x hx y hy hne; exact ind hx.1 hy.1 hne }
  refine ⟨stage,fun n => ⟨Nat.lt_succ_self _,?_⟩⟩
  exact fun _ hx => ⟨hx.1,hx.2.trans (show (z n).val < (z (n+1)).val from hzmono (Nat.lt_succ_self n))⟩

theorem full_of_chain (g : SimpleGraph Carrier) (s : ℕ → Stage g)
    (step : ∀ n, Extends (s (n+1)) (s n)) :
    ∃ S : Set Carrier, g.IsIndepSet S ∧ typeLT S = target := by
  let S : Set Carrier := ⋃ n, (s n).points
  have growing : Monotone (fun n => (s n).points) := monotone_nat_of_le_succ (fun n => (step n).2)
  have inc : StrictMono (fun n => (s n).n) := strictMono_nat_of_lt_succ (fun n => (step n).1)
  refine ⟨S,?_,le_antisymm ((Ordinal.type_set_le _).trans_eq carrier_type) ?_⟩
  · intro x hx y hy hne
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    exact (s (max i j)).indep (growing (le_max_left i j) hi) (growing (le_max_right i j) hj) hne
  · apply (norm.le_iff_forall_le Ordinal.isSuccLimit_omega0).mpr
    intro d hd
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hd
    let f (x : (s n).points) : S := ⟨x.val,Set.mem_iUnion.mpr ⟨n,x.2⟩⟩
    exact (norm.strictMono.monotone (Nat.cast_le.mpr (inc.id_le n))).trans
      ((s n).mass.trans (W19NeighborhoodPruning.monoBound f (fun _ _ h => h)))

theorem obstruction (g : SimpleGraph Carrier) :
    WellFounded (Extends (g := g)) ↔ ¬∃ S : Set Carrier, g.IsIndepSet S ∧ typeLT S = target := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · intro no ⟨S,hi,ht⟩
    obtain ⟨s,h⟩ := chain_of_full g S hi ht
    exact no.false ⟨s,h⟩
  · exact fun no => ⟨fun s => no (full_of_chain g s.1 s.2)⟩
end
end W19ObstructionChain
