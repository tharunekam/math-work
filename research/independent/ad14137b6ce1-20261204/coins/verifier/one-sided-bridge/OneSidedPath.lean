import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace IndependentCoins489584.OneSided

/-- The original slope-three guards, measured from the top of the word. -/
def capacity (d : ℕ) : ℕ :=
  if d ≤ 2 then d else if d < 7 then 2 else if d = 7 then 3
  else if d < 15 then 4 else if d < 19 then 5 else max 6 ((d-1)/3)

inductive Digit | neg | zero | pos
  deriving DecidableEq, Repr

def Digit.p : Digit → ℕ
  | .pos => 1
  | _ => 0

def Digit.n : Digit → ℕ
  | .neg => 1
  | _ => 0

def Digit.signed (z : Digit) : ℤ := (z.p : ℤ)-z.n

def bitNat (b : Bool) : ℕ := if b then 1 else 0

def WordValue (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => f x+2*WordValue f xs

def tally (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => f x + tally f xs

def topPrice (merged top : Bool) : ℕ := if top && !merged then 1 else 0

def expense (merged neg top : Bool) (ds : List Digit) : ℕ :=
  if neg then tally Digit.n ds else tally Digit.p ds + topPrice merged top

def score (merged neg top : Bool) (ds : List Digit) : ℤ :=
  (expense merged neg top ds : ℤ) - expense merged (!neg) top ds

def use (neg : Bool) (z : Digit) : ℕ := if neg then z.n else z.p

theorem expense_cons (m o t : Bool) (z : Digit) (ds : List Digit) :
    expense m o t (z::ds) = expense m o t ds + use o z := by
  cases o <;> simp [expense,tally,use,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem score_cons (m o t : Bool) (z : Digit) (ds : List Digit) :
    score m o t (z::ds) = score m o t ds + ((use o z : ℤ)-use (!o) z) := by
  unfold score
  rw [expense_cons,expense_cons]
  omega

/-- A guarded descending expansion. The lists store the most recently read
(lowest) digit first. Initial carry-one paths omit the ordinary leading half bit. -/
inductive Run (merged neg : Bool) : List Bool → Bool → List Digit → Bool → Prop
  | leadingHalf : Run merged neg [true] false [.pos] false
  | leadingCarry : Run merged neg [true] true [.zero] true
  | read {bits top ds upper} (old : Run merged neg bits top ds upper)
      (b low : Bool) (z : Digit)
      (localEq : z.signed = (bitNat b : ℤ)+bitNat low-2*bitNat upper)
      (guard : expense merged neg top (z::ds) ≤ capacity (bits.length+1)) :
      Run merged neg (b::bits) top (z::ds) low

def topValue (top : Bool) (n : ℕ) := bitNat top * 2^n

theorem Run.values {m o bs t ds c} (h : Run m o bs t ds c) :
    ds.length=bs.length ∧
    topValue t bs.length+WordValue Digit.p ds + 0 =
      WordValue bitNat bs + bitNat c + WordValue Digit.n ds ∧
    2*(WordValue Digit.n ds+1) ≤ 2^bs.length ∧
    2^bs.length ≤ 2*WordValue bitNat bs ∧ WordValue bitNat bs < 2^bs.length := by
  induction h with
  | leadingHalf => decide
  | leadingCarry => decide
  | @read bs top ds upper old b low z localEq guard ih =>
    obtain ⟨len,eq,np,lo,hi⟩ := ih
    have step : topValue top (bs.length+1)=2*topValue top bs.length := by
      simp [topValue,pow_succ]; ring
    have nle : z.n≤1 := by cases z <;> decide
    have ble : bitNat b≤1 := by cases b <;> decide
    simp only [Digit.signed] at localEq
    simp only [List.length_cons,WordValue,step,pow_succ]
    refine ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem Run.guard_last {m o bs t ds c} (h : Run m o bs t ds c) :
    expense m o t ds ≤ capacity bs.length := by
  cases h with
  | leadingHalf => cases m <;> cases o <;> decide
  | leadingCarry => cases m <;> cases o <;> decide
  | read _ _ _ _ _ guard => exact guard

/-- A stored spare/score cell has a genuine guarded witness. The two tracked
inequalities permit downward closure without changing the underlying path. -/
def Witness (m : Bool) (bs : List Bool) (o c : Bool) (spare code : ℕ) : Prop :=
  ∃ top ds, Run m o bs top ds c ∧ spare+expense m o top ds≤capacity bs.length ∧
    (code : ℤ)-8 ≤ score m o top ds

theorem witness_lower {m bs o c a v a' v'}
    (w : Witness m bs o c a v) (ha : a'≤a) (hv : v'≤v) : Witness m bs o c a' v' := by
  obtain ⟨t,ds,path,space,gain⟩ := w
  exact ⟨t,ds,path,by omega,by omega⟩

/-- One certified clipped transition can be lifted to a real digit. -/
theorem witness_step {m bs o upper spare code}
    (w : Witness m bs o upper spare code) (b low : Bool) (z : Digit)
    (localEq : z.signed=(bitNat b : ℤ)+bitNat low-2*bitNat upper)
    {inc newSpare newCode : ℕ} (cap : capacity (bs.length+1)=capacity bs.length+inc)
    (space : newSpare+use o z≤spare+inc)
    (gain : (newCode : ℤ)≤(code : ℤ)+use o z-use (!o) z) :
    Witness m (b::bs) o low newSpare newCode := by
  obtain ⟨top,ds,path,oldSpace,oldGain⟩ := w
  have budget : newSpare+expense m o top (z::ds)≤capacity (bs.length+1) := by
    rw [expense_cons]; omega
  exact ⟨top,z::ds,.read path b low z localEq (by omega),budget,by rw [score_cons]; omega⟩

/-- An accepting profile cell provides the two signed masks as an ordinary
digit word with exact total, the negative-side room, and a guarded longer side. -/
theorem witness_end {m bs o code} (w : Witness m bs o false 0 code) (good : 8≤code) :
    ∃ top ds, Run m o bs top ds false ∧ ds.length=bs.length ∧
      topValue top bs.length+WordValue Digit.p ds =
        WordValue bitNat bs + WordValue Digit.n ds ∧
      2*WordValue Digit.n ds<2^bs.length ∧
      WordValue Digit.n ds<WordValue bitNat bs ∧
      expense m (!o) top ds≤expense m o top ds := by
  obtain ⟨top,ds,path,_,gain⟩ := w
  obtain ⟨len,eq,half,lead,_⟩ := path.values
  simp [bitNat] at eq
  unfold score at gain
  exact ⟨top,ds,path,len,eq,by omega,by omega,by omega⟩

end IndependentCoins489584.OneSided

#print axioms IndependentCoins489584.OneSided.witness_step
#print axioms IndependentCoins489584.OneSided.witness_end
