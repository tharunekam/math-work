import FleetHelpers.LinkCertificate
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Logic.Equiv.Fin.Basic

namespace FleetHelpers.MaskFamilies
open FleetHelpers.LinkCertificate

/-- Pack the first Boolean into the least significant bit. -/
def pack : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * pack bs

@[simp] theorem pack_zero (b : Bool) (bs : List Bool) :
    (pack (b::bs)).testBit 0 = b := by
  cases b <;> simp [pack, Nat.testBit_zero, Nat.add_mod]

@[simp] theorem pack_succ (b : Bool) (bs : List Bool) (i : Nat) :
    (pack (b::bs)).testBit (i+1) = (pack bs).testBit i := by
  rw [Nat.testBit_succ]
  congr 1
  cases b <;> simp [pack]
  omega

def encode {α : Type*} (l : List α) (p : α → Bool) := pack (l.map p)

theorem encode_at {α : Type*} (l : List α) (p : α → Bool) (i : Nat) (hi : i < l.length) :
    (encode l p).testBit i = p l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => exact pack_zero (p a) (as.map p)
    | succ i => simpa [encode] using ih i (by simpa using hi)

private theorem present_cons (n : Nat) (b : Bool) (bs : List Bool) :
    present (n+1) (pack (b::bs)) =
      if b then 0 :: (present n (pack bs)).map Nat.succ else (present n (pack bs)).map Nat.succ := by
  unfold present
  rw [List.range_succ_eq_map]
  have shift : ((pack (b::bs)).testBit ∘ Nat.succ) = (pack bs).testBit :=
    funext (fun i => pack_succ b bs i)
  simp only [List.filter_cons, List.filter_map, shift, pack_zero]
 
theorem map_present {α : Type*} (d : α) (l : List α) (p : α → Bool) :
    (present l.length (encode l p)).map (fun i => l[i]?.getD d) = l.filter p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    change ((present (as.length+1) (pack (p a :: as.map p))).map _) = _
    rw [present_cons]
    cases h : p a <;> simpa [h, List.map_map, Function.comp_def, encode] using ih

def selected {α : Type*} [DecidableEq α] (d : α) (l : List α) (mask : Nat) : Finset α :=
  ((present l.length mask).map (fun i => l[i]?.getD d)).toFinset

theorem selected_encode {α : Type*} [DecidableEq α] (d : α) (l : List α) (F : Finset α)
    (h : F ⊆ l.toFinset) : selected d l (encode l (fun e => decide (e ∈ F))) = F := by
  unfold selected
  rw [map_present]
  ext a
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right,fun hf => ⟨List.mem_toFinset.mp (h hf),hf⟩⟩

theorem encoded_card {α : Type*} [DecidableEq α] (d : α) (l : List α) (F : Finset α)
    (h : F ⊆ l.toFinset) (hn : l.Nodup) :
    (present l.length (encode l (fun e => decide (e ∈ F)))).length = F.card := by
  let p := fun e => decide (e ∈ F)
  have hl := congrArg List.length (map_present d l p)
  simp only [List.length_map] at hl
  have he := selected_encode d l F h
  unfold selected at he
  rw [map_present] at he
  rw [hl, ← List.toFinset_card_of_nodup (hn.filter p)]
  exact congrArg Finset.card he

def asEdge (n : Nat) (t : List Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val ∈ t)

def relabel {α β : Type*} [DecidableEq β] (f : α → β) (F : Finset (Finset α)) :
    Finset (Finset β) := F.image (fun E => E.image f)

def extend {n : Nat} (A P : Finset (Finset (Fin n))) : Finset (Finset (Fin (n+1))) :=
  relabel Fin.castSucc A ∪ P.image (fun e => insert (Fin.last n) (e.image Fin.castSucc))

/-- The removed vertex maps to the last position and surviving labels undergo π. -/
def place {n : Nat} (v : Fin (n+1)) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' v).trans ((Equiv.optionCongr π).trans (finSuccEquiv' (Fin.last n)).symm)

@[simp] theorem place_removed {n : Nat} (v : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    place v π v = Fin.last n := by simp [place]

@[simp] theorem place_survivor {n : Nat} (v : Fin (n+1)) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    place v π (v.succAbove i) = (π i).castSucc := by simp [place]

theorem relabel_comp {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ)
    (F : Finset (Finset α)) : relabel g (relabel f F) = relabel (g ∘ f) F := by
  simp [relabel, Finset.image_image, Function.comp_def]

theorem relabel_injective_edge {α β : Type*} [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) : Function.Injective (fun e : Finset α => e.image f) := by
  intro a b h
  ext v
  simpa only [Finset.mem_image, hf.eq_iff, exists_eq_right] using
    (show f v ∈ a.image f ↔ f v ∈ b.image f by
      change a.image f = b.image f at h
      rw [h])

theorem relabel_card {α β : Type*} [DecidableEq β] (e : α ≃ β) (F : Finset (Finset α)) :
    (relabel e F).card = F.card :=
  Finset.card_image_of_injective _ (relabel_injective_edge e e.injective)

theorem relabel_uniform {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (F : Finset (Finset α)) (k : Nat) (h : F.IsUniform k) : (relabel e F).IsUniform k := by
  intro S hS
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
  rw [Finset.card_image_of_injective _ e.injective]
  exact h T hT

theorem relabel_safe {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ≃ β)
    (A P : Finset (Finset α)) (safe : ∀ E ∈ A, ¬ E.powersetCard 2 ⊆ P) :
    ∀ E ∈ relabel f A, ¬ E.powersetCard 2 ⊆ relabel f P := by
  intro E he hsub
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp he
  apply safe T hT
  intro Q hQ
  obtain ⟨inside,two⟩ := Finset.mem_powersetCard.mp hQ
  have mapped : Q.image f ∈ (T.image f).powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.image_subset_image inside, (Finset.card_image_of_injective _ f.injective).trans two⟩
  obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp (hsub mapped)
  exact (relabel_injective_edge f f.injective eq) ▸ hB

/-- Rebuild a family from the edges avoiding and using an arbitrary vertex. -/
def extendAt {n : Nat} (v : Fin (n+1)) (A P : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (n+1))) :=
  relabel v.succAbove A ∪ P.image (fun e => insert v (e.image v.succAbove))

theorem place_extend {n : Nat} (v : Fin (n+1)) (π : Equiv.Perm (Fin n))
    (A P : Finset (Finset (Fin n))) :
    relabel (place v π) (extendAt v A P) = extend (relabel π A) (relabel π P) := by
  simp [relabel, extendAt, extend, Finset.image_union, Finset.image_image,
    Finset.image_insert, Function.comp_def]

end FleetHelpers.MaskFamilies
