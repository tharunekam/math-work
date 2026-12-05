module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Convert

@[expose] public section

namespace Erdos41.SumsetCircuits

/-- An additive rectangle may not have two distinct rows and two distinct columns. -/
def RectangleFree (A : Set ℕ) : Prop :=
  ∀ s t u v : ℕ, s + u ∈ A → s + v ∈ A → t + u ∈ A → t + v ∈ A →
    s = t ∨ u = v

inductive Op (n : ℕ)
  | atom
  | join (l r : Fin n)
  | add (l r : Fin n)
  deriving DecidableEq

/-- Gate values include their minima. Every gate has a nonempty value. -/
structure Circuit (n : ℕ) where
  op : Fin n → Op n
  val : Fin n → Finset ℕ
  pivot : Fin n → ℕ
  pivot_mem : ∀ i, pivot i ∈ val i
  pivot_le : ∀ i x, x ∈ val i → pivot i ≤ x
  valid : ∀ i, match op i with
    | .atom => val i = {pivot i}
    | .join l r => l.val < i.val ∧ r.val < i.val ∧ val i = val l ∪ val r ∧
      pivot i = min (pivot l) (pivot r)
    | .add l r => l.val < i.val ∧ r.val < i.val ∧
      (∀ x, x ∈ val i ↔ ∃ u ∈ val l, ∃ v ∈ val r, x = u + v) ∧
      pivot i = pivot l + pivot r

variable {n : ℕ} (C : Circuit n) (A : Set ℕ)

def Fits (i : Fin n) (t : ℕ) : Prop := ∀ y ∈ C.val i, t + y ∈ A

private theorem unique_offset (ha : RectangleFree A) (i : Fin n) (y s t : ℕ)
    (hy : y ∈ C.val i) (hn : C.pivot i < y)
    (hs : C.Fits A i s) (ht : C.Fits A i t) : s = t := by
  exact (ha s t _ _ (hs _ (C.pivot_mem i)) (hs _ hy)
    (ht _ (C.pivot_mem i)) (ht _ hy)).resolve_right (by omega)

noncomputable def offset (i : Fin n) : ℕ := by
  classical
  exact if h : ∃ t, C.Fits A i t then h.choose else 0

private theorem offset_eq (ha : RectangleFree A) (i : Fin n) (y t : ℕ)
    (hy : y ∈ C.val i) (hn : C.pivot i < y) (ht : C.Fits A i t) :
    C.offset A i = t := by
  have h : ∃ s, C.Fits A i s := ⟨t, ht⟩
  classical
  simpa only [offset, dif_pos h] using C.unique_offset A ha i y h.choose t hy hn h.choose_spec ht

def IsJoin (i : Fin n) : Prop :=
  match C.op i with
  | .join _ _ => True
  | _ => False

noncomputable def label (i : Fin n) : ℕ :=
  match C.op i with
  | .join l r => C.offset A i + max (C.pivot l) (C.pivot r)
  | _ => 0

private theorem charge (ha : RectangleFree A) (i : Fin n) (t y : ℕ)
    (ht : C.Fits A i t) (hy : y ∈ C.val i) (hn : C.pivot i < y) :
    ∃ g, C.IsJoin g ∧ C.label A g = t + y := by
  have hv := C.valid i
  cases he : C.op i with
  | atom =>
    rw [he] at hv
    have : y = C.pivot i := Finset.mem_singleton.mp (hv ▸ hy)
    omega
  | join l r =>
    rw [he] at hv
    obtain ⟨hl, hr, hu, hm⟩ := hv
    have hc : C.offset A i = t := C.offset_eq A ha i y t hy hn ht
    rw [hu, Finset.mem_union] at hy
    rcases hy with h | h
    · by_cases hp : C.pivot l < y
      · exact C.charge A ha l t y (fun z hz => ht _ (hu ▸ Finset.mem_union_left _ hz)) h hp
      · have hlp := C.pivot_le l y h
        refine ⟨i, by simp [IsJoin, he], ?_⟩
        simp only [label, he, hc]
        omega
    · by_cases hp : C.pivot r < y
      · exact C.charge A ha r t y (fun z hz => ht _ (hu ▸ Finset.mem_union_right _ hz)) h hp
      · have hrp := C.pivot_le r y h
        refine ⟨i, by simp [IsJoin, he], ?_⟩
        simp only [label, he, hc]
        omega
  | add l r =>
    rw [he] at hv
    obtain ⟨hl, hr, hu, hm⟩ := hv
    obtain ⟨u, hU, v, hV, rfl⟩ := (hu y).mp hy
    by_cases hp : C.pivot l < u
    · have hh : C.Fits A l (t + v) := by
        intro z hz
        have H := ht (z + v) ((hu _).mpr ⟨z,hz,v,hV,rfl⟩)
        convert H using 1 <;> omega
      obtain ⟨g,hg,hx⟩ := C.charge A ha l (t+v) u hh hU hp
      exact ⟨g,hg,by omega⟩
    · have hq : C.pivot r < v := by omega
      have hh : C.Fits A r (t + u) := by
        intro z hz
        have H := ht (u + z) ((hu _).mpr ⟨u,hU,z,hz,rfl⟩)
        simpa [Nat.add_assoc] using H
      obtain ⟨g,hg,hx⟩ := C.charge A ha r (t+u) v hh hV hq
      exact ⟨g,hg,by omega⟩
termination_by i.val

/-- Even with sharing, a nonempty output with unique pair sums needs at least
one binary union for every element after its minimum. -/
theorem union_gate_bound (out : Fin n) (ha : RectangleFree (C.val out : Set ℕ)) :
    (C.val out).card ≤ (Finset.univ.filter (fun i => ∃ l r, C.op i = .join l r)).card + 1 := by
  classical
  let A : Set ℕ := C.val out
  let gates := Finset.univ.filter (fun i => ∃ l r, C.op i = .join l r)
  have hs : (C.val out).erase (C.pivot out) ⊆ gates.image (C.label A) := by
    intro y hy
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
    have hle := C.pivot_le out y hm
    have hfit : C.Fits A out 0 := by intro z hz; simpa [A] using hz
    obtain ⟨g,hg,he⟩ := C.charge A ha out 0 y hfit hm (by omega)
    refine Finset.mem_image.mpr ⟨g, ?_, by simpa using he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases hop : C.op g with
    | join l r => exact ⟨l,r,hop⟩
    | atom => simp [IsJoin, hop] at hg
    | add l r => simp [IsJoin, hop] at hg
  have H := (Finset.card_le_card hs).trans (Finset.card_image_le)
  have H' := Finset.card_erase_add_one (C.pivot_mem out)
  change (C.val out).card ≤ gates.card + 1
  omega

end Erdos41.SumsetCircuits
