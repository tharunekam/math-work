module
public import Init
@[expose] public section
namespace A350417.Event.Numeric

abbrev Key := Nat × Nat
abbrev Catalog := List (List Key)

def strict (v : Nat) (k : Nat → Bool) : Bool :=
  match v with
  | 0 => k 0
  | .succ w => k (.succ w)

theorem strict_eq (v : Nat) (k : Nat → Bool) : strict v k = k v := by
  cases v <;> rfl

/-- Remove a matching first batch from each candidate terminal trace. -/
def tails (key : Key) : Catalog → Catalog
  | [] => []
  | []::rest => tails key rest
  | (first::suffix)::rest =>
    if first=key then suffix::tails key rest else tails key rest

theorem mem_tails (key : Key) (suffix : List Key) (candidates : Catalog) :
    suffix ∈ tails key candidates ↔ key::suffix ∈ candidates := by
  induction candidates with
  | nil => simp [tails]
  | cons head rest ih =>
    cases head with
    | nil => simp [tails,ih]
    | cons a as =>
      by_cases h : a=key
      · subst a
        simp [tails,ih]
      · simp [tails,h,ih,Ne.symm h]

/-- First nonzero base-64 digit. The fuel exceeds the last possible offset. -/
def firstDigit : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, z => if z%64 = 0 then 1+firstDigit fuel (z/64) else 0

def check (atlas : Nat → List (Nat × Nat)) (n H : Nat) :
    Nat → Nat → Nat → Nat → Nat → Catalog → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, t, free, avail, old, accepted =>
    (atlas free).all fun (m, inc) =>
      if m &&& avail = m then
        strict (old+inc) fun next =>
        strict (firstDigit (n+1) next) fun d =>
        strict (t+d) fun u =>
        let suffixes := tails (t,m) accepted
        if H ≤ u then suffixes.contains [] else
          strict (next / (64^d)) fun shifted =>
          strict (shifted%64) fun released =>
          strict (avail ^^^ m) fun remaining =>
          strict (shifted-released) fun future =>
          check atlas n H fuel u released remaining future suffixes
      else true

/-- Arithmetic catalog of all distinct positive widths with their two codes. -/
def entries : Nat → Nat → List (Nat × Nat)
  | 0,F => if F = 0 then [(0,0)] else []
  | k+1,F => entries k F ++
      if k+1≤F then (entries k (F-(k+1))).map
        (fun (m,c) => (m+2^(k+1),c+(k+1)*64^(k+1))) else []

end A350417.Event.Numeric
