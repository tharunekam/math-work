import CrossingMatrix

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

structure Encoding where
  size : Nat
  universe : Nat
  column : Nat → Nat

def Encoding.Covers (e : Encoding) (word : Nat) : Prop :=
  ∃ i, i < e.size ∧ e.universe.testBit i = true ∧
    ∀ j < 45, (e.column j).testBit i = word.testBit j

def Encoding.join (a b : Encoding) : Encoding where
  size := a.size+b.size
  universe := append a.universe b.universe a.size
  column := fun j => append (a.column j) (b.column j) a.size

theorem Encoding.join_left {a b : Encoding} {w : Nat} (h : a.Covers w) : (a.join b).Covers w := by
  obtain ⟨i,hi,live,cols⟩ := h
  refine ⟨i, by change i < a.size+b.size; omega, ?_, ?_⟩
  · simpa only [Encoding.join,append_get,if_pos hi] using live
  · intro j hj
    simpa only [Encoding.join,append_get,if_pos hi] using cols j hj

theorem Encoding.join_right {a b : Encoding} {w : Nat} (h : b.Covers w) : (a.join b).Covers w := by
  obtain ⟨i,hi,live,cols⟩ := h
  have ge : ¬ a.size+i < a.size := by omega
  have idx : a.size+i-a.size = i := by omega
  refine ⟨a.size+i, by change a.size+i < a.size+b.size; omega, ?_, ?_⟩
  · simpa only [Encoding.join,append_get,if_neg ge,idx] using live
  · intro j hj
    simpa only [Encoding.join,append_get,if_neg ge,idx] using cols j hj

def Encoding.atIndex (e : Encoding) (i word : Nat) : Bool :=
  decide (i < e.size) && e.universe.testBit i &&
    (List.range 45).all (fun j => decide ((e.column j).testBit i = word.testBit j))

def Encoding.verify (e : Encoding) : Nat → List Nat → Bool
  | _, [] => true
  | i, w::ws => e.atIndex i w && e.verify (i+1) ws

theorem Encoding.of_verified (e : Encoding) (ws : List Nat) (start : Nat)
    (checked : e.verify start ws = true) {w : Nat} (member : w ∈ ws) : e.Covers w := by
  induction ws generalizing start with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons v vs ih =>
    have both := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp member with eq | tail
    · subst w
      have ht := Bool.and_eq_true_iff.mp both.1
      have first := Bool.and_eq_true_iff.mp ht.1
      exact ⟨start, of_decide_eq_true first.1, first.2, fun j hj =>
        of_decide_eq_true (List.all_eq_true.mp ht.2 j (List.mem_range.mpr hj))⟩
    · exact ih (start+1) both.2 tail

theorem Encoding.represents {e : Encoding} {s : Nat → Bool} (h : e.Covers (mask s 45 45)) :
    Represents e.universe e.column s := by
  obtain ⟨i,_,alive,cols⟩ := h
  exact ⟨i,alive,fun j hj => (cols j hj).trans (mask_testBit s 45 45 j hj)⟩

end Erdos142Interval90.CrossingMatrix
