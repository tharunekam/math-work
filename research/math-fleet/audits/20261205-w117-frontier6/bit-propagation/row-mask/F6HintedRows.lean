import F6MaskedRows
namespace Green17FastPropagation.F6.Hinted
open Green17FastPropagation Green17FastPropagation.F6 Green17FastPropagation.F6.Masked

def checkWords (s : Marks) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, tape =>
    let r := decodeRow (tape % 65536)
    let v := (tape / 65536) % 512
    let m := remaining r s
    r.legal && (if m = 0 then true else if m = 2^v then
      checkWords (s.remember (v,RowColor r)) fuel (tape / 33554432) else false)

theorem contradiction (n tape : Nat) (f : Nat → Bool) (s : Marks)
    (model : Model f) (good : s.correct f) (pass : checkWords s n tape = true) : False := by
  induction n generalizing s tape with
  | zero => cases pass
  | succ n ih =>
    simp only [checkWords, Bool.and_eq_true_iff] at pass
    obtain ⟨legal, continuation⟩ := pass
    let r := decodeRow (tape % 65536)
    let v := (tape / 65536) % 512
    let rem := remaining r s
    obtain ⟨i,live,col⟩ := remaining_witness r f s model legal good
    change rem.testBit i = true at live
    change (if rem = 0 then true else if rem = 2^v then
      checkWords (s.remember (v,RowColor r)) n (tape / 33554432) else false) = true at continuation
    split at continuation
    next zero => simp [zero] at live
    next nonzero =>
      split at continuation
      next single =>
        have hb := congrArg (fun x : Nat => x.testBit i) single
        simp only [live, Nat.testBit_two_pow, Bool.true_eq, decide_eq_true_eq] at hb
        exact ih _ _ (remember_correct _ f _ good (hb ▸ col)) continuation
      next => cases continuation

inductive Tree where
  | leaf (length tape : Nat)
  | split (cell : Nat) (yes no : Tree)

def Tree.checked : Tree → Marks → Bool
  | .leaf n v, s => checkWords s n v
  | .split v y n, s => y.checked (s.remember (v,true)) && n.checked (s.remember (v,false))

theorem Tree.impossible (t : Tree) (s : Marks) (f : Nat → Bool)
    (model : Model f) (known : s.correct f) (pass : t.checked s = true) : False := by
  induction t generalizing s with
  | leaf n v => exact contradiction n v f s model known pass
  | split v y n ihy ihn =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp pass
    cases h : f v with
    | false => exact ihn _ (remember_correct _ f _ known h) hn
    | true => exact ihy _ (remember_correct _ f _ known h) hy

theorem exclude_tree (guard : List Lit) (t : Tree) (checked : t.checked (seed guard) = true) :
    Excluded guard := by
  intro f model cube
  exact t.impossible _ f model (seed_correct _ f cube) checked

#print axioms Tree.impossible
end Green17FastPropagation.F6.Hinted
