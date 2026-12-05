import FleetHelpers.SixColorMasks

namespace FleetHelpers.SixColorEncoding
open FleetHelpers.SixColorMasks

def pack : List Bool → Nat
  | [] => 0
  | h::t => 2*pack t + if h then 1 else 0

theorem pack_bound (a : List Bool) : pack a < 2^a.length := by
  induction a with
  | nil => decide
  | cons h t ih =>
    simp only [pack,List.length_cons,Nat.pow_succ]
    cases h <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem pack_bit (a : List Bool) (n : Nat) (h : n<a.length) : (pack a).testBit n = a[n] := by
  induction a generalizing n with
  | nil => simp at h
  | cons x a ih =>
    cases n with
    | zero =>
      rw [Nat.testBit_zero]
      cases x <;> simp [pack]
    | succ n =>
      rw [Nat.testBit_succ]
      have half : pack (x::a) / 2 = pack a := by
        change (2*pack a + if x then 1 else 0)/2 = pack a
        cases x <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
      rw [half]
      exact ih n (by simpa using h)

def endpoints : Nat → Fin 6 × Fin 6
  | 0 => (0,2) | 1 => (0,3) | 2 => (0,4) | 3 => (0,5)
  | 4 => (1,2) | 5 => (1,3) | 6 => (1,4) | 7 => (1,5)
  | 8 => (2,4) | 9 => (2,5) | 10 => (3,4) | _ => (3,5)

def Encode (p : Fin 6 → Fin 6 → Fin 6 → Bool) : Nat :=
  pack (List.ofFn fun t : Fin 12 =>
    p (endpoints t.val).1 (endpoints t.val).1 (endpoints t.val).2)

theorem encode_lt (p : Fin 6 → Fin 6 → Fin 6 → Bool) : Encode p < 4096 := by
  apply Nat.lt_of_lt_of_eq (pack_bound _)
  simp

private theorem coordinates : ∀ i j : Fin 6, i<j → i.val/2≠j.val/2 →
    index i.val j.val < 12 ∧ endpoints (index i.val j.val) = (i,j) := by decide +kernel

theorem read_cross (p : Fin 6 → Fin 6 → Fin 6 → Bool) (i j : Fin 6)
    (h : i<j) (separate : i.val/2≠j.val/2) :
    (Encode p).testBit (index i.val j.val) = p i i j := by
  obtain ⟨small,ends⟩ := coordinates i j h separate
  unfold Encode
  rw [pack_bit _ _ (by simpa using small),List.getElem_ofFn,ends]

/-- A tensor with the standard absent matching determines a unique choice
of the twelve remaining pair directions via its repeated slots. -/
theorem out_eq (p : Fin 6 → Fin 6 → Fin 6 → Bool)
    (same : ∀ i j : Fin 6,i.val/2=j.val/2 → p i i j=false)
    (cross : ∀ i j : Fin 6,i.val/2≠j.val/2 → p i i j = !(p j j i)) (i j : Fin 6) :
    out (Encode p) i.val j.val = p i i j := by
  by_cases eq : i.val/2=j.val/2
  · simp [out,eq,same i j eq]
  by_cases lt : i<j
  · have lv : i.val<j.val := lt
    simp [out,eq,lv,read_cross p i j lt eq]
  have ne : i.val≠j.val := by intro e; apply eq; rw [e]
  have gt : j<i := by change j.val<i.val; change ¬i.val<j.val at lt; omega
  have nl : ¬i.val<j.val := lt
  rw [cross i j eq]
  simp [out,eq,nl,read_cross p j i gt (Ne.symm eq)]

#print axioms pack_bit
#print axioms out_eq
end FleetHelpers.SixColorEncoding
