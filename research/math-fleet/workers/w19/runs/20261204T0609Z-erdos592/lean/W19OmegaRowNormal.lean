/- SPDX-License-Identifier: Apache-2.0
On the first transfinite one-summand carrier, a full copy has independent
rows and row-by-row eventual avoidance in both orders of every pair.
-/
import W19EventuallyBoundedRows
import W19OmegaRows
namespace W19OmegaRowNormal
open Ordinal Set W19OmegaRows
noncomputable section

theorem no_last (n : ℕ) : NoMaxOrder (Nest ℕ n) := by
  apply Ordinal.isSuccPrelimit_type_lt_iff.mp
  rw [level_type]
  exact (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
    (Ordinal.opow_ne_zero (n : Ordinal.{0}) Ordinal.omega0_ne_zero)).isSuccPrelimit

def image (e : Carrier ↪o Carrier) (f : ℕ → ℕ) (W : (i : ℕ) → Set (Nest ℕ (f i))) : Set Carrier :=
  ⋃ i, (fun x => e (row (f i) x)) '' W i

theorem full_image (e : Carrier ↪o Carrier) (f : ℕ → ℕ) (hf : StrictMono f)
    (W : (i : ℕ) → Set (Nest ℕ (f i))) (mass : ∀ i, typeLT (W i)=rank (f i)) :
    typeLT (image e f W)=target := by
  apply le_antisymm ((Ordinal.type_set_le _).trans_eq carrier_type)
  have norm : Order.IsNormal (fun b : Ordinal.{0} => (ω : Ordinal) ^ ((ω : Ordinal) ^ b)) :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
  apply (norm.le_iff_forall_le Ordinal.isSuccLimit_omega0).mpr
  intro d hd
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hd
  have hidx : rank n ≤ rank (f n) := norm.strictMono.monotone (Nat.cast_le.mpr (hf.id_le n))
  let incl (x : W n) : image e f W := ⟨e (row (f n) x.1),
    Set.mem_iUnion.mpr ⟨n, x.1,x.2,rfl⟩⟩
  exact hidx.trans ((mass n).ge.trans (W19NeighborhoodPruning.monoBound incl
    (fun _ _ h => e.strictMono (row_mono _ h))))

theorem normalize (g : SimpleGraph Carrier) (hg : g.CliqueFree 3) :
    ∃ e : Carrier ↪o Carrier, ∃ f : ℕ → ℕ, StrictMono f ∧
    ∃ W : (i : ℕ) → Set (Nest ℕ (f i)), typeLT (image e f W)=target ∧
      (∀ i,typeLT (W i)=rank (f i)) ∧
      (∀ i x y, ¬g.Adj (e (row (f i) x)) (e (row (f i) y))) ∧
      ∀ i j, ∃ z∈W i, ∀ x∈W i, z<x → ∃ w∈W j, ∀ y∈W j, w<y →
        ¬g.Adj (e (row (f i) x)) (e (row (f j) y)) := by
  classical
  have (n : ℕ) : NoMaxOrder (Nest ℕ n) := no_last n
  obtain ⟨e,_,ind⟩ := homogeneous_rows g hg
  obtain ⟨f,hf,W,hW,regular⟩ := W19EventuallyBoundedRows.select g hg (Nest ℕ)
    (fun n => (ω : Ordinal.{0})^(n : Ordinal.{0})) level_type (fun n x => e (row n x))
  exact ⟨e,f,hf,W, full_image e f hf W hW, hW,fun i x y => ind (row _ x) (row _ y) rfl,regular⟩
end
end W19OmegaRowNormal
