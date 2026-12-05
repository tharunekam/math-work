module

public import Init

@[expose] public section

namespace Erdos41.SumsetCircuits

/-- An additive rectangle may not have two distinct rows and two distinct columns. -/
def RectangleFree (A : Nat → Prop) : Prop :=
  ∀ s t u v : Nat, A (s+u) → A (s+v) → A (t+u) → A (t+v) →
    s = t ∨ u = v

inductive Op (n : Nat)
  | atom
  | join (l r : Fin n)
  | add (l r : Fin n)
  deriving DecidableEq

/-- Gate values include their minima. Every gate has a nonempty value. -/
structure Circuit (n : Nat) where
  op : Fin n → Op n
  val : Fin n → List Nat
  distinct : ∀ i, (val i).Nodup
  pivot : Fin n → Nat
  pivot_mem : ∀ i, pivot i ∈ val i
  pivot_le : ∀ i x, x ∈ val i → pivot i ≤ x
  valid : ∀ i, match op i with
    | .atom => val i = [pivot i]
    | .join l r => l.val < i.val ∧ r.val < i.val ∧ (∀ x, x ∈ val i ↔ x ∈ val l ∨ x ∈ val r) ∧
      pivot i = min (pivot l) (pivot r)
    | .add l r => l.val < i.val ∧ r.val < i.val ∧
      (∀ x, x ∈ val i ↔ ∃ u ∈ val l, ∃ v ∈ val r, x = u + v) ∧
      pivot i = pivot l + pivot r

namespace Circuit

variable {n : Nat} (C : Circuit n) (A : Nat → Prop)

def Fits (i : Fin n) (t : Nat) : Prop := ∀ y ∈ C.val i, A (t+y)

private theorem unique_offset (ha : RectangleFree A) (i : Fin n) (y s t : Nat)
    (hy : y ∈ C.val i) (hn : C.pivot i < y)
    (hs : C.Fits A i s) (ht : C.Fits A i t) : s = t := by
  exact (ha s t _ _ (hs _ (C.pivot_mem i)) (hs _ hy)
    (ht _ (C.pivot_mem i)) (ht _ hy)).resolve_right (by omega)

noncomputable def offset (i : Fin n) : Nat := by
  letI := Classical.propDecidable
  exact if h : ∃ t, C.Fits A i t then h.choose else 0

private theorem offset_eq (ha : RectangleFree A) (i : Fin n) (y t : Nat)
    (hy : y ∈ C.val i) (hn : C.pivot i < y) (ht : C.Fits A i t) :
    C.offset A i = t := by
  have h : ∃ s, C.Fits A i s := ⟨t, ht⟩
  letI := Classical.propDecidable
  simpa only [offset, dif_pos h] using C.unique_offset A ha i y h.choose t hy hn h.choose_spec ht

def IsJoin (i : Fin n) : Prop :=
  match C.op i with
  | .join _ _ => True
  | _ => False

def joinGates : List (Fin n) :=
  (List.finRange n).filter (fun i => match C.op i with | .join _ _ => true | _ => false)

noncomputable def label (i : Fin n) : Nat :=
  match C.op i with
  | .join l r => C.offset A i + max (C.pivot l) (C.pivot r)
  | _ => 0

private theorem charge (ha : RectangleFree A) (i : Fin n) (t y : Nat)
    (ht : C.Fits A i t) (hy : y ∈ C.val i) (hn : C.pivot i < y) :
    ∃ g, C.IsJoin g ∧ C.label A g = t + y := by
  have hv := C.valid i
  cases he : C.op i with
  | atom =>
    simp only [he] at hv
    have : y = C.pivot i := by simpa [hv] using hy
    omega
  | join l r =>
    simp only [he] at hv
    obtain ⟨hl, hr, hu, hm⟩ := hv
    have hc : C.offset A i = t := C.offset_eq A ha i y t hy hn ht
    rw [hu] at hy
    rcases hy with h | h
    · by_cases hp : C.pivot l < y
      · exact C.charge A ha l t y (fun z hz => ht _ ((hu z).mpr (.inl hz))) h hp
      · have hlp := C.pivot_le l y h
        refine ⟨i, by simp [IsJoin, he], ?_⟩
        simp only [label, he, hc]
        omega
    · by_cases hp : C.pivot r < y
      · exact C.charge A ha r t y (fun z hz => ht _ ((hu z).mpr (.inr hz))) h hp
      · have hrp := C.pivot_le r y h
        refine ⟨i, by simp [IsJoin, he], ?_⟩
        simp only [label, he, hc]
        omega
  | add l r =>
    simp only [he] at hv
    obtain ⟨hl, hr, hu, hm⟩ := hv
    obtain ⟨u, hU, v, hV, rfl⟩ := (hu y).mp hy
    by_cases hp : C.pivot l < u
    · have hh : C.Fits A l (t + v) := by
        intro z hz
        have H := ht (z + v) ((hu _).mpr ⟨z,hz,v,hV,rfl⟩)
        have heq : t + v + z = t + (z + v) := by omega
        rw [heq]
        exact H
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
decreasing_by all_goals omega

end Circuit

variable {n : Nat} (C : Circuit n)

/-- Even with sharing, a nonempty output with unique pair sums needs at least
one binary union for every element after its minimum. -/
theorem union_gate_bound (out : Fin n) (ha : RectangleFree (fun z => z ∈ C.val out)) :
    (C.val out).length ≤ C.joinGates.length + 1 := by
  let A : Nat → Prop := fun z => z ∈ C.val out
  have H : C.val out ⊆ C.pivot out :: C.joinGates.map (C.label A) := by
    intro y hy
    by_cases heq : y = C.pivot out
    · simp [heq]
    · have hle := C.pivot_le out y hy
      have hfit : C.Fits A out 0 := by intro z hz; simpa [A] using hz
      obtain ⟨g,hg,hv⟩ := C.charge A ha out 0 y hfit hy (by omega)
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨g, ?_, by simpa using hv⟩
      apply List.mem_filter.mpr
      refine ⟨by simp, ?_⟩
      cases hop : C.op g with
      | join l r => simp [hop]
      | atom => simp [Circuit.IsJoin, hop] at hg
      | add l r => simp [Circuit.IsJoin, hop] at hg
  simpa using (C.distinct out).length_le_of_subset H

#print axioms union_gate_bound

end Erdos41.SumsetCircuits
