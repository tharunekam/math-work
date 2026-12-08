module
prelude
public import Init.Data.List.MinMax
public import Init.Data.List.Sort
public import Init.Data.List.Nat
public import Init.Data.List.Range
public import Init.Data.List.Impl
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Log2
public import Init.Data.Nat.Gcd
public import Init.WFTactics
@[expose] public section

namespace WitegFiniteAbundance

def slabExponent (L v : Nat) : Nat := (L / v).log2 + 1

def tagProducts (L : Nat) : List Nat → List Nat
  | [] => [1]
  | q :: qs =>
    let rest := tagProducts L qs
    rest ++ (rest.map (q * ·)).filter (· < L)

def slabCandidates (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (tagProducts L tags).flatMap fun d =>
    (List.range (L.log2 + 1)).filterMap fun i =>
      let v := w ^ i * d
      let p := 2 ^ slabExponent L v * v - 1
      if v < L ∧ L ≤ p ∧ p < 2*L ∧ permit p then some (p,d) else none

def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tail := selections xs
    tail ++ tail.map (x :: ·)

def admissibleChoices (pool : Nat) (candidates : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  (selections candidates).filter (fun xs => decide ((xs.map Prod.snd).prod ∣ pool))

end WitegFiniteAbundance

namespace WitegDonorFilter

def powStep (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e => (powStep a m fuel (e/2) ^ 2 * a ^ (e%2)) % m

def powMod (a e m : Nat) : Nat := powStep a m (e.log2+1) e

def permitted (w p : Nat) : Bool :=
  decide (2100 ≤ p ∧ p ≠ w) &&
  [3,5,7,19].all (fun q => (p+1)%q != 0) &&
  [2,3,5,7,11].all (fun a => powMod a (p-1) p == 1)

end WitegDonorFilter

namespace WitegSlabJump

def jump (L x y : Nat) : Nat := max L (2 ^ (x / (y - x) + 1).log2)

end WitegSlabJump
