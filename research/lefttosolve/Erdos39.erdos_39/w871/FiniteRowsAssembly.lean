prelude
import Horizon123Encoding
import Init.Data.List.Pairwise
import Init.Data.List.Lemmas
import Init.Omega
import Init.RCases

namespace Erdos39.FiniteRowsAssembly
open BoundedDyadicCodec BoundedSidonAssembly

private theorem disjoint_join {I : Type} (rows : I → List Nat) (tag : I → Nat)
    (uniqueTag : ∀ a b, tag a=tag b → a=b)
    (rownd : ∀ i, (rows i).Nodup)
    (tagged : ∀ i, ∀ x ∈ rows i, x.log2=tag i) (ids : List I) (nd : ids.Nodup) :
    (ids.flatMap rows).Nodup := by
  induction ids with
  | nil => exact List.nodup_nil
  | cons i ids ih =>
    rw [List.flatMap_cons]
    have hd := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨rownd i,ih hd.2,?_⟩
    intro a ha b hb eq
    obtain ⟨k,hk,hb⟩ := List.mem_flatMap.mp hb
    subst b
    have ident := uniqueTag i k ((tagged i a ha).symm.trans (tagged k a hb))
    exact hd.1 (ident ▸ hk)

/-- Encode a finite family of disjoint dyadic rows. Existence, exact total
cardinality, and Sidon uniqueness all concern the same finite list. -/
theorem assemble {I : Type} {J : Nat} (hJ : 0<J) (ids : List I) (nd : ids.Nodup)
    (tag quota : I → Nat) (rows : I → List Nat) (bounded : ∀ i, tag i≤J)
    (uniqueTag : ∀ a b, tag a=tag b → a=b)
    (spec : ∀ i, (rows i).Nodup ∧ (rows i).length=quota i ∧
      ∀ x ∈ rows i, 2^(tag i)≤x ∧ x<2^(tag i+1))
    (gap : ∀ i k, ∀ a ∈ rows i, ∀ b ∈ rows i, ∀ d ∈ rows k, ∀ e ∈ rows k,
      a<b → d<e → b-a=e-d → a=d ∧ b=e) :
    ∃ S : List Nat, S.Nodup ∧ S.length=(ids.map quota).sum ∧
      (∀ i ∈ ids, ∀ x ∈ rows i, encode J x∈S) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∀ e ∈ S, a+b=d+e →
        (a=d ∧ b=e) ∨ (a=e ∧ b=d) := by
  let raw := ids.flatMap rows
  have tagged i x (hx : x∈rows i) : 0<x ∧ x.log2=tag i := by
    have bounds := (spec i).2.2 x hx
    have hp := Nat.pow_pos (n:=tag i) (by decide : 0<2)
    exact ⟨by omega,(Nat.log2_eq_iff (by omega)).2 bounds⟩
  have positive (x : Nat) (hx : x∈raw) : 0<x := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    exact (tagged i x hi).1
  have cap (x : Nat) (hx : x∈raw) : x.log2≤J := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    rw [(tagged i x hi).2]
    exact bounded i
  have unique : UniqueInternalDifferences (·∈raw) Nat.log2 := by
    intro a b d e ha hb hd he hab hde h₁ h₂ same
    obtain ⟨i,_,ia⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,_,jb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k,_,kd⟩ := List.mem_flatMap.mp hd
    obtain ⟨l,_,le⟩ := List.mem_flatMap.mp he
    have ij := uniqueTag i j ((tagged i a ia).2.symm.trans (h₁.trans (tagged j b jb).2))
    have kl := uniqueTag k l ((tagged k d kd).2.symm.trans (h₂.trans (tagged l e le).2))
    subst j; subst l
    exact gap i k a ia b jb d kd e le hab hde same
  have sz : ∀ i, (rows i).length=quota i := fun i => (spec i).2.1
  refine ⟨raw.map (encode J),?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (disjoint_join rows tag uniqueTag (fun i => (spec i).1)
      (fun i x h => (tagged i x h).2) ids nd)
    intro x y hx hy neq eq
    exact neq (Horizon123Encoding.encode_injective hJ (positive x hx) (positive y hy) (cap x hx) (cap y hy) eq)
  · simp [raw,List.length_flatMap,sz]
  · intro i hi x hx
    exact List.mem_map_of_mem (List.mem_flatMap_of_mem hi hx)
  · have enc (x : Nat) (hx : x∈raw.map (encode J)) : Encoded J (·∈raw) x := List.mem_map.mp hx
    intro a ha b hb d hd e he eq
    exact encoded_is_sidon hJ positive cap unique (enc a ha) (enc b hb) (enc d hd) (enc e he) eq

end Erdos39.FiniteRowsAssembly
