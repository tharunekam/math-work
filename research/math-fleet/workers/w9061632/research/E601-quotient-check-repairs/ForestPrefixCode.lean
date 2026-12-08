import ForestOrderStructure
import Mathlib.Data.Set.Card

/-! Prefix-tree embeddings for forests with finite ancestor sets. -/

namespace OrdinalRay

open Set

/-- Encode any finite-ancestor forest in the fixed tree of finite words.
The coordinate of an ancestor is the cardinality of its own upper cone.
The reserved blank makes the coding valid without a choice of a default vertex. -/
theorem FiniteAncestorOrder.embeds_in_prefix_tree {V : Type} (t : FiniteAncestorOrder V) :
    ∃ e : V ↪ List (Option V), ∀ x y, (e y).IsPrefix (e x) ↔ t.le x y := by
  classical
  let U (x : V) : Set V := {y : V | t.le x y}
  let d (x : V) := Set.ncard (U x)
  have sub {x y : V} (xy : t.le x y) : U y ⊆ U x := fun z yz => t.le_trans x y z xy yz
  have strict {x y : V} (xy : t.le x y) (ne : x ≠ y) : d y < d x :=
    Set.ncard_lt_ncard ⟨sub xy,fun rev => ne (t.le_antisymm _ _ xy (rev (t.le_refl x)))⟩ (t.upper_finite x)
  have weak {x y : V} (xy : t.le x y) : d y ≤ d x :=
    Set.ncard_le_ncard (sub xy) (t.upper_finite x)
  have unique {x a b : V} (xa : t.le x a) (xb : t.le x b) (eq : d a = d b) : a = b := by
    by_contra ne
    rcases t.upper_chain x a b xa xb with ab | ba
    · exact (strict ab ne).ne eq.symm
    · exact (strict ba (fun h => ne h.symm)).ne eq
  let slot (x : V) (i : ℕ) : Option V :=
    if h : ∃ a : V, t.le x a ∧ d a = i then some h.choose else none
  have read {x a : V} {i : ℕ} : slot x i = some a ↔ t.le x a ∧ d a = i := by
    by_cases h : ∃ b : V, t.le x b ∧ d b = i
    · have hit := h.choose_spec
      simp only [slot,h,↓reduceDIte,Option.some.injEq]
      exact ⟨fun eq => eq ▸ hit,fun ha => unique hit.1 ha.1 (hit.2.trans ha.2.symm)⟩
    · constructor
      · simp [slot,h]
      · exact fun ha => (h ⟨a,ha⟩).elim
  have agree {x y : V} (xy : t.le x y) {i : ℕ} (hi : i ≤ d y) : slot y i = slot x i := by
    cases s : slot x i with
    | none =>
      cases q : slot y i with
      | none => rfl
      | some a =>
        obtain ⟨ya,da⟩ := read.mp q
        have eq := read.mpr (And.intro (t.le_trans _ _ _ xy ya) da)
        rw [s] at eq
        contradiction
    | some a =>
      obtain ⟨xa,da⟩ := read.mp s
      apply read.mpr
      refine ⟨?_,da⟩
      rcases t.upper_chain x y a xy xa with ya | ay
      · exact ya
      · by_cases eq : a = y
        · exact eq ▸ t.le_refl a
        · exact ((strict ay eq).not_ge (da.le.trans hi)).elim
  let word (x : V) := List.ofFn (fun i : Fin (d x+1) => slot x i.val)
  have len (x : V) : (word x).length = d x+1 := by simp [word]
  have nth (x : V) (i : ℕ) (h : i < (word x).length) : (word x)[i] = slot x i := by simp only [word,List.getElem_ofFn]
  have law (x y : V) : (word y).IsPrefix (word x) ↔ t.le x y := by
    constructor
    · intro pref
      have iy : d y < (word y).length := by rw [len]; omega
      have eq := pref.getElem iy
      rw [nth,nth] at eq
      exact (read.mp (eq.symm.trans (read.mpr ⟨t.le_refl y,rfl⟩))).1
    · intro xy
      have bound : (word y).length ≤ (word x).length := by simpa only [len,Nat.add_le_add_iff_right] using weak xy
      apply List.prefix_iff_getElem.mpr
      refine ⟨bound,fun i hi => ?_⟩
      rw [nth,nth]
      apply agree xy
      rw [len] at hi
      omega
  have inj : Function.Injective word := by
    intro x y eq
    have fwd : (word y).IsPrefix (word x) := by rw [eq]
    have rev : (word x).IsPrefix (word y) := by rw [eq]
    exact t.le_antisymm _ _ ((law x y).mp fwd) ((law y x).mp rev)
  exact ⟨⟨word,inj⟩,law⟩

end OrdinalRay

#print axioms OrdinalRay.FiniteAncestorOrder.embeds_in_prefix_tree
