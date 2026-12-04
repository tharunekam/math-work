import SevenHighStrongData
import SharpPacking

/-! Transparent decoder for bounded high-exponent rank certificates.
The threshold-five code, rounded rough ceiling, and first-omitted candidate
convention follow the fleet's frozen `rank_cutoff_experiment.py`. A decoded
tree is ordinary `SevenHigh.SharpCert` and must pass the existing Strong
checker. Neither the rough guard nor the decoder is trusted for soundness. -/

set_option autoImplicit false
namespace SevenHigh.RankPacking
open SevenHigh.Packing

/-- Count zero bits up to a limit; a terminating one is consumed if present. -/
def zeros : Nat → Nat → Nat × Nat
  | 0, buf => (0, buf)
  | fuel + 1, buf => if buf % 2 == 1 then (0, buf / 2) else
    let r := zeros fuel (buf / 2)
    (r.1 + 1, r.2)

inductive Code where
  | rank (k : Nat)
  | explicitDelta (delta : Nat)

def readCode (buf : Nat) : Code × Nat :=
  let pref := zeros 5 buf
  if pref.1 < 5 then (.rank pref.1, pref.2) else
    let b := pref.2 / 2
    if pref.2 % 2 == 1 then
      let g := zeros 64 b
      let size := 2 ^ g.1
      (.rank (5 + size + g.2 % size - 1), g.2 / size)
    else if b % 2 == 0 then (.explicitDelta 0, b / 2) else
      let rest := b / 2
      (.explicitDelta ((rest % 256) * 2 ^ ((rest / 256) % 64)), rest / 16384)

def rough (X : List Nat) (L : Nat) : Bool :=
  let W := (opens X).map (fun p => max L (2*p - 1)) ++ List.replicate (ledgerLeft X) L
  Nat.blt ((2^256 + 1)*2188*succProd X*succProd W*(L+1))
    (2*2^256*2187*X.prod*precProd W*(L-3))

def ceiling (X : List Nat) : Nat → Nat → Nat
  | 0, h => h
  | fuel+1, h => if rough X h then h else ceiling X fuel (2*h)

def roundCeiling (N U : Nat) : Nat :=
  if U ≤ N then U else
    let d := U-N
    let unit := 2^((d.log2+1)-8)
    let m := (d+unit-1)/unit
    let u := if 255 < m then 2*unit else unit
    N+((d+u-1)/u)*u

def rankBound (window : Nat) (X : List Nat) (N k : Nat) : Nat :=
  if k == 0 && decide (5 ≤ N) && SevenHighStrong.sharpOk X N (window*N) then N else
    let H := roundCeiling N (ceiling X 512 (max 5 N))
    ((branchPrimes X N H)[k]?).getD H

def decode (window : Nat) : Nat → List Nat → Nat → Nat → SharpCert × Nat
  | 0, _, _, buf => (.cut, buf)
  | fuel+1, X, N, buf =>
    let r := readCode buf
    let U := match r.1 with
      | .rank k => rankBound window X N k
      | .explicitDelta d => N+d
    let init : List (Nat × SharpCert) × Nat := ([], r.2)
    let result := (branchPrimes X N U).foldl (fun st p =>
      let child := decode window fuel (p::X) (p+1) st.2
      ((p,child.1)::st.1,child.2)) init
    (.node U (window*U) result.1.reverse,result.2)

/-- A proof-only structural observation of exact bounds and child order. -/
def traceTree : Nat → SharpCert → List (Nat × Nat × List Nat)
  | 0, _ => []
  | _+1, .cut => []
  | fuel+1, .node U V children => (U,V,children.map Prod.fst) ::
    children.flatMap (fun b => traceTree fuel b.2)

end SevenHigh.RankPacking
