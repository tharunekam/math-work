import M2Slice

namespace E19MatchTwo.BitScan
open E19Enum

def union {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::xs => f a ||| union f xs

theorem bit_union {α : Type} (f : α → Nat) (xs : List α) (t : Nat) :
    (union f xs).testBit t = true ↔ ∃ a ∈ xs, (f a).testBit t = true := by
  induction xs with
  | nil => simp [union]
  | cons a tail ih => simp [union,Nat.testBit_or,ih]

def hitWord (ray : Nat → Nat) (n mask : Nat) :=
  union (fun k => if mask.testBit k then ray k else 0) (List.range n)

theorem bit_hit (ray : Nat → Nat) (n mask t : Nat) :
    (hitWord ray n mask).testBit t = true ↔
    ∃ k, k < n ∧ mask.testBit k = true ∧ (ray k).testBit t = true := by
  rw [hitWord,bit_union]
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨k,List.mem_range.mp hk,?_⟩
    split at h
    next yes => exact ⟨yes,h⟩
    next => simp at h
  · rintro ⟨k,hk,h1,h2⟩
    exact ⟨k,List.mem_range.mpr hk,by simpa only [h1,if_true] using h2⟩

def allCodes := 2^165-1

def awayCalc (vertexRay : Nat → Nat) (a : Nat) := allCodes ^^^ hitWord vertexRay 11 (vmask a)

theorem apart_of_away {vertexRay : Nat → Nat} {a t : Nat} (ht : t < 165)
    (vertex : ∀ k, k < 11 → (vertexRay k).testBit t = (vmask t).testBit k)
    (cap : vmask t < 2^11) (bit : (awayCalc vertexRay a).testBit t = true) :
    apart t a = true := by
  have nohit : (hitWord vertexRay 11 (vmask a)).testBit t = false := by
    simp only [awayCalc,allCodes,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,ht,decide_true] at bit
    cases h : (hitWord vertexRay 11 (vmask a)).testBit t with
    | false => rfl
    | true =>
      rw [h] at bit
      exact False.elim (Bool.noConfusion bit)
  have disj : vmask t &&& vmask a = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.zero_testBit]
    by_cases small : k < 11
    · cases left : (vmask t).testBit k with
      | false => rfl
      | true =>
        cases right : (vmask a).testBit k with
        | false => rfl
        | true =>
          have h := (bit_hit vertexRay 11 (vmask a) t).mpr ⟨k,small,right,(vertex k small).trans left⟩
          simp only [nohit,Bool.false_eq_true] at h
    · have pow : 2^11 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le cap pow)]
      rfl
  exact beq_iff_eq.mpr disj

def refusal (away : Nat → Nat) (s : State) (ab : Nat × Nat) : Nat :=
  if s.contains ab.1 && s.contains ab.2 && apart ab.1 ab.2 then away ab.1 &&& away ab.2 else 0

def candidate (s : State) (t : Nat) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, apart a b = true → apart t a = true → apart t b = true → False

def covered (pairRay away : Nat → Nat) (used : Nat) (s : State)
    (pairs : List (Nat × Nat)) (direct : Nat) : Bool :=
  (hitWord pairRay 55 used ||| union (refusal away s) pairs ||| direct) == allCodes

theorem mask_of_covered {pairRay away : Nat → Nat} {used : Nat} {s : State}
    {pairs : List (Nat × Nat)} {direct : Nat}
    (check : covered pairRay away used s pairs direct = true)
    (mask : fastOccupied s = used) (t : Nat) (ht : t < 165) (ok : allowed s t = true)
    (pairBits : ∀ k, k < 55 → (pairRay k).testBit t = (pairMask t).testBit k)
    (apartBits : ∀ a ∈ s, (away a).testBit t = true → apart t a = true)
    (good : candidate s t) : direct.testBit t = true := by
  have total := congrArg (fun n : Nat => n.testBit t) (beq_iff_eq.mp check)
  change (hitWord pairRay 55 used ||| union (refusal away s) pairs ||| direct).testBit t = allCodes.testBit t at total
  simp only [allCodes,Nat.testBit_two_pow_sub_one,ht,decide_true,Nat.testBit_or,Bool.or_eq_true] at total
  rcases total with (blocked | refused) | listed
  · obtain ⟨k,hk,occupiedK,targetK⟩ := (bit_hit _ _ _ _).mp blocked
    have eqmask := (fastOccupied_eq s).symm.trans mask
    have zero : used &&& pairMask t = 0 := by
      simpa only [allowed,ht,decide_true,Bool.true_and,beq_iff_eq,eqmask] using ok
    have h := congrArg (fun n : Nat => n.testBit k) zero
    have bitK := (pairBits k hk).symm.trans targetK
    simp only [Nat.testBit_and,occupiedK,bitK,Bool.true_and,Nat.zero_testBit,Bool.true_eq_false] at h
  · obtain ⟨⟨a,b⟩,_,h⟩ := (bit_union _ _ _).mp refused
    simp only [refusal] at h
    split at h
    next hmem =>
      have mem : (a ∈ s ∧ b ∈ s) ∧ apart a b = true := by
        simpa only [Bool.and_eq_true,List.contains_iff_mem] using hmem
      have hits : (away a).testBit t = true ∧ (away b).testBit t = true := by
        simpa only [Nat.testBit_and,Bool.and_eq_true] using h
      exact False.elim (good a mem.1.1 b mem.1.2 mem.2 (apartBits _ mem.1.1 hits.1) (apartBits _ mem.1.2 hits.2))
    next => simp at h
  · exact listed

end E19MatchTwo.BitScan
