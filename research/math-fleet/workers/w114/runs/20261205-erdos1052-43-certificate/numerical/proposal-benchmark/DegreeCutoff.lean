import MathFleet.W114.ZeroThree

/-! Recover the cutoff after the requested number of eligible successors.
The first candidate of each factor group is sorted once. Doubling a popped
candidate generates an increasing queue of later candidates. -/
namespace MathFleet.W114.Stream47

private def firstAbove (b p : ℕ) : ℕ :=
  let v := 2*p
  let ratio := (b+1+v)/v
  let lower := v*2^(ratio.log2)
  (if lower ≤ b+1 then 2*lower else lower)-1

private def initial (leap : Bool) (b H : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], p, acc =>
    let q0 := firstAbove b p
    let q := if leap && q0%3==0 then 2*q0+1 else q0
    if q ≤ H then q::acc else acc
  | x::xs, p, acc =>
    let no := initial leap b H xs p acc
    if H<2*p*x-1 then no else initial leap b H xs (p*x) no

private def eligible (classify : ℕ → Bool) (q : ℕ) : Bool :=
  q != 23 && q != 137 && q != 547 && !classify q

private def seek (classify : ℕ → Bool) (leap : Bool) (H : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _, _, _ => H
  | fuel+1, degree, base, pending, reverse =>
    let (front,back) := if pending.isEmpty then (reverse.reverse,[]) else (pending,reverse)
    let pick := match base, front with
      | [], [] => none
      | q::qs, [] => some (q, qs, [])
      | [], q::qs => some (q, [], qs)
      | q::qs, r::rs => if q ≤ r then some (q,qs,front) else some (r,base,rs)
    match pick with
    | none => H
    | some (q,bs,fs) =>
      let next := if leap then 4*q+3 else 2*q+1
      let append := if next ≤ H then next::back else back
      if eligible classify q then
        if degree ≤ 1 then q+1 else seek classify leap H fuel (degree-1) bs fs append
      else seek classify leap H fuel degree bs fs append

def cutoffAfterUsing (classify : ℕ → Bool) (skipThird : Bool) (b c H degree : ℕ) (xs : List ℕ) : ℕ :=
  let leap := skipThird && c==0 && 3<b && xs.all (fun f => f%3 != 0)
  if degree=0 then b+1
  else
    let groups := (List.range (c+1)).foldl (fun acc j => initial leap b H xs (3^j) acc) []
    seek classify leap H (128*(groups.length+1)) degree (groups.mergeSort Nat.ble) [] []

abbrev cutoffAfter := cutoffAfterUsing ZeroThree.compositeTest false

end MathFleet.W114.Stream47
