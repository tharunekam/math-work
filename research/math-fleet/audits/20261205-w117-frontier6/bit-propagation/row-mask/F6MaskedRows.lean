import F6DecisionTree
set_option exponentiation.threshold 512
namespace Green17FastPropagation.F6.Masked
open Green17FastPropagation Green17FastPropagation.F6

def block : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, d =>
    let b := block k d
    b ||| (b <<< (2^k*d))

private theorem block_has (k d t : Nat) (h : t < 2^k) :
    (block k d).testBit (t*d) = true := by
  induction k generalizing t with
  | zero =>
    have ht : t = 0 := by simpa using h
    simp [ht, block]
  | succ k ih =>
    rw [block, Nat.testBit_or, Bool.or_eq_true_iff]
    by_cases e : t < 2^k
    · exact Or.inl (ih t e)
    · right
      have hle : 2^k ≤ t := by omega
      have less : t - 2^k < 2^k := by rw [Nat.pow_succ] at h; omega
      have hs : 2^k*d ≤ t*d := Nat.mul_le_mul_right d hle
      rw [Nat.testBit_shiftLeft]
      simp [hs, ← Nat.sub_mul, ih (t-2^k) less]

def progressMask (k d a : Nat) : Nat :=
  (block k d ||| 2 ^ (2 ^ k * d)) <<< a

private theorem progression_has (k d a t : Nat) (ht : t ≤ 2^k) :
    (progressMask k d a).testBit (a+t*d) = true := by
  simp only [progressMask, Nat.testBit_shiftLeft, Nat.le_add_right, decide_true,
    Bool.true_and, Nat.add_sub_cancel_left, Nat.testBit_or]
  rw [Bool.or_eq_true_iff]
  by_cases he : t = 2^k
  · exact Or.inr (by subst t; exact Nat.testBit_two_pow_self)
  · exact Or.inl (block_has k d t (by omega))

def RowColor : Row → Bool
  | .blue .. | .witness => true
  | _ => false

def support : Row → Nat
  | .red j a => progressMask 1 (j+1) a
  | .blue j a => progressMask 4 (j+1) a
  | .pair j => 2 ^ (278-2*(j+1)) ||| 2 ^ (278-(j+1))
  | .end277 => 2^277
  | .end276 => 2^276
  | .witness => (2^15-1) <<< 261

theorem row_has (r : Row) (l : Lit) (hl : l ∈ r.clause) :
    (support r).testBit l.1 = true ∧ l.2 = RowColor r := by
  cases r with
  | red j a =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    exact ⟨progression_has 1 (j+1) a t (by have := List.mem_range.mp ht; omega), rfl⟩
  | blue j a =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    exact ⟨progression_has 4 (j+1) a t (by have := List.mem_range.mp ht; omega), rfl⟩
  | pair j =>
    simp only [Row.clause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl <;> simp [support, RowColor, Nat.testBit_two_pow]
  | end277 =>
    have h : l = (277,false) := by simpa [Row.clause] using hl
    subst l
    exact ⟨Nat.testBit_two_pow_self, rfl⟩
  | end276 =>
    have h : l = (276,false) := by simpa [Row.clause] using hl
    subst l
    exact ⟨Nat.testBit_two_pow_self, rfl⟩
  | witness =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    have small := List.mem_range.mp ht
    refine ⟨?_, rfl⟩
    change ((2^15-1) <<< 261).testBit (261+t) = true
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp [small]

def opposite (s : Marks) (color : Bool) : Nat := if color then s.blue else s.red

def remaining (r : Row) (s : Marks) : Nat :=
  let m := support r
  m ^^^ (m &&& opposite s (RowColor r))

theorem remaining_witness (r : Row) (f : Nat → Bool) (s : Marks)
    (model : Model f) (legal : r.legal = true) (known : s.correct f) :
    ∃ i, (remaining r s).testBit i = true ∧ f i = RowColor r := by
  obtain ⟨l,hl,good⟩ := model r legal
  obtain ⟨inMask,same⟩ := row_has r l hl
  have color : f l.1 = RowColor r := good.trans same
  have missing : (opposite s (RowColor r)).testBit l.1 = false := by
    cases e : RowColor r with
    | false =>
      simp only [opposite, Bool.false_eq_true, ↓reduceIte]
      cases k : s.red.testBit l.1 with
      | false => rfl
      | true => exact False.elim (Bool.noConfusion ((known.1 _ k).symm.trans (color.trans e)))
    | true =>
      simp only [opposite, ↓reduceIte]
      cases k : s.blue.testBit l.1 with
      | false => rfl
      | true => exact False.elim (Bool.noConfusion ((known.2 _ k).symm.trans (color.trans e)))
  exact ⟨l.1, by simp [remaining, Nat.testBit_xor, Nat.testBit_and, inMask, missing], color⟩

def checkRows (s : Marks) : List Nat → Bool
  | [] => false
  | k :: keys =>
    let r := decodeRow k
    let m := remaining r s
    r.legal && (if m = 0 then true else
      let v := m.log2
      if m = 2^v then checkRows (s.remember (v,RowColor r)) keys else false)

theorem contradiction (keys : List Nat) (f : Nat → Bool) (s : Marks)
    (model : Model f) (good : s.correct f) (pass : checkRows s keys = true) : False := by
  induction keys generalizing s with
  | nil => cases pass
  | cons k rest ih =>
    simp only [checkRows, Bool.and_eq_true_iff] at pass
    obtain ⟨legal, continuation⟩ := pass
    let r := decodeRow k
    let rem := remaining r s
    obtain ⟨i,live,col⟩ := remaining_witness r f s model legal good
    change rem.testBit i = true at live
    change (if rem = 0 then true else if rem = 2^rem.log2 then
      checkRows (s.remember (rem.log2,RowColor r)) rest else false) = true at continuation
    split at continuation
    next zero => simp [zero] at live
    next nonzero =>
      split at continuation
      next single =>
        have hb := congrArg (fun x : Nat => x.testBit i) single
        simp only [live, Nat.testBit_two_pow, Bool.true_eq, decide_eq_true_eq] at hb
        exact ih _ (remember_correct _ f _ good (hb ▸ col)) continuation
      next => cases continuation

inductive Tape where
  | leaf (ticket : String)
  | split (cell : Nat) (yes no : Tape)

def keys (ticket : String) : List Nat :=
  ticket.toList.map fun c => c.toNat - 65536

def Tape.checked : Tape → Marks → Bool
  | .leaf ticket, s => checkRows s (keys ticket)
  | .split v y n, s => y.checked (s.remember (v,true)) && n.checked (s.remember (v,false))

theorem Tape.impossible (t : Tape) (s : Marks) (f : Nat → Bool)
    (model : Model f) (known : s.correct f) (pass : t.checked s = true) : False := by
  induction t generalizing s with
  | leaf ticket => exact contradiction _ f s model known pass
  | split v y n ihy ihn =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp pass
    cases h : f v with
    | false => exact ihn _ (remember_correct _ f _ known h) hn
    | true => exact ihy _ (remember_correct _ f _ known h) hy

theorem exclude_tape (guard : List Lit) (t : Tape)
    (checked : t.checked (seed guard) = true) : Excluded guard := by
  intro f model cube
  exact t.impossible _ f model (seed_correct _ f cube) checked

#print axioms Tape.impossible
#print axioms contradiction
end Green17FastPropagation.F6.Masked
