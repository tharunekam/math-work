import FleetHelpers.PackedLinear

namespace FleetHelpers.PackedDual

open FleetHelpers.DualCertificate FleetHelpers.PackedLinear

structure Summary where
  constant : Int
  key : Int
  bound : Nat
deriving DecidableEq

def describe (base : Nat) (r : Row) : Summary :=
  ⟨r.constant, encode base r.coefficients, norm r.coefficients⟩

def Covers (base : Nat) (r : Row) (s : Summary) : Prop :=
  r.constant = s.constant ∧ encode base r.coefficients = s.key ∧ norm r.coefficients ≤ s.bound

def empty : Summary := ⟨0,0,0⟩

def Summary.add (s t : Summary) : Summary :=
  ⟨s.constant + t.constant,s.key + t.key,s.bound + t.bound⟩

def Summary.scale (k : Nat) (s : Summary) : Summary :=
  ⟨(k : Int) * s.constant,(k : Int) * s.key,k * s.bound⟩

def lookup : List Summary → Nat → Summary
  | [], _ => empty
  | v :: _, 0 => v
  | _ :: t, i+1 => lookup t i

def weighted (table : List Summary) : List (Nat × Nat) → Summary
  | [] => empty
  | (i,k) :: rest => ((lookup table i).scale k).add (weighted table rest)

private theorem covers_describe (base : Nat) (r : Row) : Covers base r (describe base r) :=
  ⟨rfl,rfl,Nat.le_refl _⟩

private theorem covers_zero (base : Nat) : Covers base zero empty :=
  ⟨rfl,rfl,Nat.le_refl 0⟩

private theorem covers_add {base : Nat} {a b : Row} {s t : Summary}
    (ha : Covers base a s) (hb : Covers base b t) : Covers base (a.add b) (s.add t) := by
  obtain ⟨ac,ak,an⟩ := ha
  obtain ⟨bc,bk,bn⟩ := hb
  refine ⟨?_,?_,?_⟩
  · change a.constant + b.constant = s.constant + t.constant
    rw [ac,bc]
  · change encode base (plus a.coefficients b.coefficients) = s.key + t.key
    rw [encode_plus,ak,bk]
  · exact Nat.le_trans (norm_plus _ _) (Nat.add_le_add an bn)

private theorem covers_scale {base : Nat} {r : Row} {s : Summary} (k : Nat)
    (hr : Covers base r s) : Covers base (Row.scale k r) (s.scale k) := by
  obtain ⟨hc,hk,hn⟩ := hr
  refine ⟨?_,?_,?_⟩
  · change (k : Int) * r.constant = (k : Int) * s.constant
    rw [hc]
  · change encode base (r.coefficients.map (fun x => (k : Int)*x)) = (k : Int)*s.key
    rw [encode_scale,hk]
  · change norm (r.coefficients.map (fun x => (k : Int)*x)) ≤ k*s.bound
    rw [norm_scale]
    exact Nat.mul_le_mul_left k hn

private theorem covers_pick (base : Nat) (ctx : List Row) (i : Nat) :
    Covers base (pick ctx i) (lookup (ctx.map (describe base)) i) := by
  induction ctx generalizing i with
  | nil => exact covers_zero base
  | cons r rs ih =>
    cases i with
    | zero => exact covers_describe base r
    | succ i => exact ih i

theorem weighted_covers (base : Nat) (ctx : List Row) (weights : List (Nat × Nat)) :
    Covers base (combine ctx weights) (weighted (ctx.map (describe base)) weights) := by
  induction weights with
  | nil => exact covers_zero base
  | cons p rest ih =>
    obtain ⟨i,k⟩ := p
    exact covers_add (covers_scale k (covers_pick base ctx i)) ih

def fastCheck (base : Nat) (table : List Summary) (ws : List (Nat × Nat)) : Bool :=
  let v := weighted table ws
  decide (v.constant < 0 ∧ v.key = 0 ∧ v.bound < base)

/-- Checking only three scalars proves the original dense certificate leaf.
The table equality is verified once per fixed context and inherited by splits. -/
theorem certify (base : Nat) (ctx : List Row) (tab : List Summary) (ws : List (Nat × Nat))
    (cache : ctx.map (describe base) = tab) (valid : fastCheck base tab ws = true) :
    check ctx (.leaf ws) = true := by
  obtain ⟨negative,key,small⟩ := of_decide_eq_true valid
  obtain ⟨hc,hk,hn⟩ := weighted_covers base ctx ws
  rw [cache] at hc hk hn
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true (by rw [hc]; exact negative),
    zeroes_of_encoded base _ (Nat.lt_of_le_of_lt hn small) (hk.trans key)⟩

end FleetHelpers.PackedDual
