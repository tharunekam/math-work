import FleetHelpers.GiraudPermutation
import FleetHelpers.RandomRestriction

/-! Ten independent vertex and pair labels determine the Giraud pattern on a quartet. -/

namespace FleetHelpers.GiraudLabels

open Finset FleetHelpers.GiraudLocal

abbrev Label (V : Type*) := Sum V (Finset V)

def slot {V : Type*} [DecidableEq V] (v : Fin 4 → V) (i : Fin 10) : Label V :=
  match i.val with
  | 0 => .inl (v 0)
  | 1 => .inl (v 1)
  | 2 => .inl (v 2)
  | 3 => .inl (v 3)
  | 4 => .inr {v 0,v 1}
  | 5 => .inr {v 0,v 2}
  | 6 => .inr {v 0,v 3}
  | 7 => .inr {v 1,v 2}
  | 8 => .inr {v 1,v 3}
  | _ => .inr {v 2,v 3}

theorem slot_injective : Function.Injective (slot (V := Fin 4) id) := by decide

noncomputable def coordinates {V : Type*} [DecidableEq V] (f : Fin 4 ↪ V) : Fin 10 ↪ Label V := by
  classical
  let g : V → Fin 4 := Function.invFun f
  have inv (i : Fin 4) : g (f i) = i := Function.leftInverse_invFun f.injective i
  let back : Label V → Label (Fin 4) := Sum.map g (Finset.image g)
  have recover (i : Fin 10) : back (slot f i) = slot id i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slot,back,inv]
  refine ⟨slot f,?_⟩
  intro i j he
  apply slot_injective
  simpa only [recover] using congrArg back he

def value {V : Type*} [DecidableEq V] (φ : Label V → Bool) (v : Fin 4 → V) : Bool :=
  local4 (readMask (fun x => φ (.inl x)) (fun x y => φ (.inr {x,y})) v)

theorem value_restriction {V : Type*} [DecidableEq V] (φ : Label V → Bool) (f : Fin 4 ↪ V) :
    value φ f = local4 (fun i => φ (coordinates f i)) := rfl

theorem value_perm {V : Type*} [DecidableEq V] (φ : Label V → Bool) (v : Fin 4 → V)
    (p : Equiv.Perm (Fin 4)) : value φ (v ∘ p) = value φ v := by
  apply local4_reindex
  intro x y
  rw [pair_comm]

/-- The pattern belongs to the unordered set if it occurs in one enumeration. -/
def Bad {V : Type*} [DecidableEq V] (φ : Label V → Bool) (E : Finset V) : Prop :=
  ∃ f : Fin 4 ↪ V, univ.map f = E ∧ value φ f = true

noncomputable def enumEquiv {V : Type*} {m : ℕ} (E : Finset V) (f : Fin m ↪ V)
    (hf : univ.map f = E) : Fin m ≃ E := by
  classical
  let g (i : Fin m) : E := ⟨f i,hf ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro i j h
    exact f.injective (congrArg Subtype.val h)
  · intro x
    have hxmem : x.val ∈ univ.map f := by rw [hf]; exact x.property
    obtain ⟨i,_,hx⟩ := mem_map.mp hxmem
    exact ⟨i,Subtype.ext hx⟩

@[simp] theorem enumEquiv_apply_val {V : Type*} {m : ℕ} {E : Finset V} (f : Fin m ↪ V)
    (hf : univ.map f = E) (i : Fin m) : (enumEquiv E f hf i).val = f i := rfl

theorem bad_iff {V : Type*} [DecidableEq V] (φ : Label V → Bool) (f : Fin 4 ↪ V) :
    Bad φ (univ.map f) ↔ value φ f = true := by
  constructor
  · rintro ⟨g,hg,yes⟩
    let a := enumEquiv (univ.map f) g hg
    let b := enumEquiv (univ.map f) f rfl
    let p := a.trans b.symm
    have eq : (g : Fin 4 → V) = (f : Fin 4 → V) ∘ p := by
      funext i
      change g i = f (b.symm (a i))
      calc
        g i = (a i).val := (enumEquiv_apply_val g hg i).symm
        _ = (b (b.symm (a i))).val := (congrArg Subtype.val (b.apply_symm_apply (a i))).symm
        _ = f (b.symm (a i)) := enumEquiv_apply_val f rfl _
    rw [eq,value_perm] at yes
    exact yes
  · intro h
    exact ⟨f,rfl,h⟩

theorem enumerate {V : Type*} (E : Finset V) {m : ℕ} (size : E.card = m) :
    ∃ f : Fin m ↪ V, univ.map f = E := by
  classical
  let e : Fin m ≃ E := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let f : Fin m ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact (e i).property
  · intro h
    exact mem_map.mpr ⟨e.symm ⟨x,h⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)⟩

end FleetHelpers.GiraudLabels
