module
prelude
public import H3BitmaskDual
import all H3BitmaskDual
import all H3Bank
public section
@[expose] section
namespace OMA.Erdos142P23.FourTermInterval.Portable23.IntegralCover
open OMA.Erdos142P23.FourTermInterval.AffineCover

/-- A progression whose first three sites have already been fixed on. -/
def blocker (yes i : Nat) : Nat → Option Window
  | 0 => none
  | k + 1 =>
    let d := k + 1
    if yes.testBit (i-d) && yes.testBit (i-2*d) && yes.testBit (i-3*d) then
      some ⟨i-3*d, d, 4, 3, 1⟩
    else blocker yes i k

structure Plan where
  price : Nat
  windows : List Window
  deriving Inhabited

/-- A contiguous interval contributes its certified capacity less its fixed occupied sites. -/
def improve (yes i available : Nat) (tails : List Plan) (best : Plan) (bound : Nat × Nat) : Plan :=
  let k := bound.1
  if k = 0 ∨ available < k then best
  else
    let later := tails[k-1]!
    let used := (List.range k).countP (fun j => yes.testBit (i+j))
    let price := bound.2 - used + later.price
    if price < best.price then ⟨price, ⟨i,1,k,bound.2,1⟩ :: later.windows⟩ else best

/-- Best partition of the undecided sites using the already-proved integral interval bank. -/
def plans (yes no : Nat) : Nat → List Plan
  | 0 => [⟨0,[]⟩]
  | r + 1 =>
    let tails := plans yes no r
    let later := tails[0]!
    let i := 89-r
    let singleton : Plan := if yes.testBit i || no.testBit i then later
      else match blocker yes i (i/3) with
        | some window => ⟨later.price, window :: later.windows⟩
        | none => ⟨later.price+1, later.windows⟩
    (bank.foldl (improve yes i (r+1) tails) singleton) :: tails

def pick (yes no : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, r + 1 =>
    if yes.testBit i || no.testBit i then pick yes no (i+1) r
    else match blocker yes i (i/3) with
      | some _ => pick yes no (i+1) r
      | none => some i

/-- Construct only ordinary duals and physical splits. Their existing sound checker
independently validates every constructed arithmetic inequality. -/
def build : Nat → Nat → Nat → Certificate
  | 0, yes, no => .dual 1 ((plans yes no 45)[0]!).windows
  | fuel + 1, yes, no =>
    let plan := (plans yes no 45)[0]!
    let fixed := (List.range' 45 45).countP (fun i => yes.testBit i)
    if fixed + plan.price ≤ 17 then .dual 1 plan.windows
    else match pick yes no 45 45 with
      | none => .dual 1 plan.windows
      | some i => .split i (build fuel (yes ||| 2^i) no) (build fuel yes (no ||| 2^i))

def witness (word : Nat) : Certificate :=
  build 45 word ((2^45-1) ^^^ word)

end OMA.Erdos142P23.FourTermInterval.Portable23.IntegralCover
end
