import Init
local notation "ℕ" => Nat
namespace SevenHigh
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && X.all (fun x => (x + 1) % c != 0))
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)
def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 2097152 == 1
def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []
def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 2187 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)
end SevenHigh
namespace SevenHighStrong
open SevenHigh
def threeCapacity (X : List ℕ) : ℕ :=
  if X.any seedResidues then ledgerLeft X else ledgerLeft X - 1
end SevenHighStrong

namespace W99.HighRootCover
open SevenHigh
abbrev root : List Nat := [23,137,547]
theorem opens_empty : opens root = [] := by decide +kernel
theorem reserved_capacity : SevenHighStrong.threeCapacity root = 4 := by decide +kernel
theorem productValue : succProd root = 1814976 := by decide +kernel
def candidates := rangeCandidates (root.any seedResidues) (opens root) (succProd root) 3 8
theorem candidate_values : candidates = [3,7,5] := by decide +kernel
theorem root_coverage : candidates.all (fun p => p == 3 || [5,7].any (fun q : Nat => q == p)) = true := by decide +kernel
theorem for_any_composite_screen (skip : Nat → Bool) (known3 : skip 3 = true) :
    candidates.all (fun p => skip p || [5,7].any (fun q : Nat => q == p)) = true := by
  rw [candidate_values]
  change ((skip 3 || false) && ((skip 7 || true) && ((skip 5 || true) && true))) = true
  simp [known3]
#print axioms for_any_composite_screen
#print axioms opens_empty
#print axioms reserved_capacity
#print axioms productValue
#print axioms candidate_values
#print axioms root_coverage
def rawWindow := rangeCandidates (root.any seedResidues) (opens root) (succProd root) 8 128
theorem three_minimum : rawWindow.all (fun p => (p+1)%3 != 0 || decide (11 ≤ p)) = true := by decide +kernel
theorem two_minimum : rawWindow.all (fun p => (p+1)%3 == 0 || p == 15 || decide (31 ≤ p)) = true := by decide +kernel
theorem exclude_fifteen : 1 < 3 ∧ 3 < 15 ∧ (15 : Nat) % 3 = 0 := by decide +kernel
theorem local_three_weight_bound (q : Nat) (hq : 11 ≤ q) :
    7*(2*(q+1)) ≤ 8*(2*q-1) := by omega
theorem local_two_weight_bound (q : Nat) (hq : 31 ≤ q) :
    11*(3*(q+1)) ≤ 12*(3*q-5) := by omega
theorem coarse_root_mass :
   (2^256+1)*2188*1814976*8^4*12 < 2*2^256*2187*1723597*7^4*11 := by decide +kernel
theorem coarse_six_bit_margin :
   65*2188*1814976*8^4*12 < 2*64*2187*1723597*7^4*11 := by decide +kernel
#print axioms three_minimum
#print axioms two_minimum
#print axioms exclude_fifteen
#print axioms local_three_weight_bound
#print axioms local_two_weight_bound
#print axioms coarse_root_mass
#print axioms coarse_six_bit_margin
end W99.HighRootCover
