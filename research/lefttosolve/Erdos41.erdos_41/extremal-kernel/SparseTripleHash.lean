module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.SparseTripleHash

private theorem nodup_run (xs : List Nat) (s : Nat) (hd : xs.Nodup)
    (hf : ∀ x ∈ xs, s.testBit x=false) :
    ∃ t, SortedTripleMask.run s xs=some t := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    have af := hf a (by simp)
    have tail : ∀ x ∈ xs, (s ||| (1 <<< a)).testBit x=false := by
      intro x hx
      have xf := hf x (List.mem_cons_of_mem a hx)
      have ne : a≠x := by rintro rfl; exact ha hx
      simp [Nat.testBit_or,Nat.testBit_shiftLeft,xf]
      intro hle
      cases hb : Nat.testBit 1 (x-a) with
      | false => rfl
      | true =>
        have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
        omega
    obtain ⟨t,hr⟩ := ih _ ht tail
    exact ⟨t,by simpa [SortedTripleMask.run,af] using hr⟩

private theorem run_sound {s t : Nat} {xs : List Nat} (h : SortedTripleMask.run s xs=some t) :
    xs.Nodup ∧ ∀ x ∈ xs, s.testBit x=false := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    cases hx : s.testBit x with
    | true => simp [SortedTripleMask.run,hx] at h
    | false =>
      have tail := ih (s := s ||| (1 <<< x)) (by simpa [SortedTripleMask.run,hx] using h)
      have fresh : x ∉ xs := by
        intro hm
        have hf := tail.2 x hm
        simp [Nat.testBit_or,Nat.testBit_shiftLeft] at hf
      refine ⟨List.nodup_cons.mpr ⟨fresh,tail.1⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact hx
      · have hf := tail.2 y hm
        rw [Nat.testBit_or] at hf
        exact (Bool.or_eq_false_iff.mp hf).1


private theorem unmap (hash : Nat → Nat) (xs : List Nat) (h : (xs.map hash).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hf,ht⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hf (List.mem_map.mpr ⟨x,hm,rfl⟩),ih ht⟩

def pass (row : List Nat) (hash : Nat → Nat) : Bool :=
  (SortedTripleMask.run 0 (((SortedTripleMask.triples row).map List.sum).map hash)).isSome

/-- Any collision in the original integer triple sums would survive every hash. -/
theorem b3_of_pass (row : List Nat) (hash : Nat → Nat) (h : pass row hash=true) :
    PrefixTransplant.B3 (fun x => x ∈ row) := by
  let xs := (SortedTripleMask.triples row).map List.sum
  cases hr : SortedTripleMask.run 0 (xs.map hash) with
  | none => simp [pass,←show xs=(SortedTripleMask.triples row).map List.sum from rfl,hr] at h
  | some t =>
    have hd := unmap hash xs (run_sound hr).1
    obtain ⟨v,hv⟩ := nodup_run xs 0 hd (by simp)
    exact SortedTripleMask.b3_of_run row hv

end Erdos41.SparseTripleHash
#print axioms Erdos41.SparseTripleHash.b3_of_pass
