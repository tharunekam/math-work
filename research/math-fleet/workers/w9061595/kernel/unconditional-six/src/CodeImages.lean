import EncodedBlocks
import ListedPerm

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

theorem rename_triangle (e : Point ≃ Point) (a b c : Point) :
    rename e {a,b,c} = {e a,e b,e c} := by simp [rename]

theorem image_code (p : List Nat) (e : Point ≃ Point)
    (he : ∀ x : Point, (e x).val = E19Enum.label p x.val) (i : Nat) (hi : i < 165) :
    imageId p i < 165 ∧ decodeBlock (imageId p i) = rename e (decodeBlock i) := by
  obtain ⟨a,b,c,eqn⟩ : ∃ a b c, fastDecode i = (a,b,c) := by
    rcases t : fastDecode i with ⟨a,b,c⟩
    exact ⟨a,b,c,rfl⟩
  have prop := decoded_components i hi
  rw [eqn] at prop
  obtain ⟨hab,hbc,hc⟩ := prop
  let A : Point := ⟨a,by omega⟩
  let B : Point := ⟨b,by omega⟩
  let C : Point := ⟨c,hc⟩
  have neqAB : A ≠ B := fun h => by have := congrArg Fin.val h; change a = b at this; omega
  have neqAC : A ≠ C := fun h => by have := congrArg Fin.val h; change a = c at this; omega
  have neqBC : B ≠ C := fun h => by have := congrArg Fin.val h; change b = c at this; omega
  have pa : pointOf a = A := Fin.ext (Nat.mod_eq_of_lt A.isLt)
  have pb : pointOf b = B := Fin.ext (Nat.mod_eq_of_lt B.isLt)
  have pc : pointOf c = C := Fin.ext (Nat.mod_eq_of_lt C.isLt)
  have src : decodeBlock i = {A,B,C} := by simp [decodeBlock,eqn,pa,pb,pc]
  have idx : imageId p i = idOf (e A).val (e B).val (e C).val := by
    simp only [imageId,eqn,he];rfl
  obtain ⟨bound,dec⟩ := index_three (e A) (e B) (e C)
    (e.injective.ne neqAB) (e.injective.ne neqAC) (e.injective.ne neqBC)
  rw [idx,src,rename_triangle];exact ⟨bound,dec⟩

theorem decode_list_image (p : List Nat) (e : Point ≃ Point)
    (he : ∀ x : Point, (e x).val = E19Enum.label p x.val) (s : State)
    (hs : ∀ i ∈ s, i < 165) :
    (∀ j ∈ orderedImage p s, j < 165) ∧
    decodeState (orderedImage p s) = relabel e (decodeState s) := by
  have eqmem (j : Nat) : j ∈ orderedImage p s ↔ ∃ i ∈ s, imageId p i = j := by
    simp [orderedImage]
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := (eqmem j).1 hj
    exact (image_code p e he i (hs i hi)).1
  · ext E
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨i,hi,rfl⟩ := (eqmem j).1 hj
      rw [(image_code p e he i (hs i hi)).2]
      apply mapped_mem
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)
    · intro h
      obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨imageId p i,(eqmem _).2 ⟨i,hi,rfl⟩,
        (image_code p e he i (hs i hi)).2⟩)

#print axioms decode_list_image
end EFL11.CodeBridge
