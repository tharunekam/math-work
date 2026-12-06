"use strict";
function strengthenSearch(src) {
 const marker='end MathFleet.W114.Stream47', at=src.indexOf(marker,src.indexOf('def cutoffAfter'));
 if(at<0)throw Error("Missing original cutoff scanner");
 const stream=`/- Advance all supported prime candidates in increasing order. Each candidate
below an accepted cutoff is visited once. -/
private def nextCutoffs (H : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _, _ => []
  | fuel+1, count, base, pending, reverse =>
    let (front,back) := if pending.isEmpty then (reverse.reverse,[]) else (pending,reverse)
    let pick := match base, front with
      | [], [] => none
      | q::qs, [] => some (q,qs,[])
      | [], q::qs => some (q,[],qs)
      | q::qs, r::rs => if q ≤ r then some (q,qs,front) else some (r,base,rs)
    match pick with
    | none => []
    | some (q,bs,fs) =>
      let next := 2*q+1
      let append := if next ≤ H then next::back else back
      if eligible q then
        (q+1) :: (if count ≤ 1 then [] else nextCutoffs H fuel (count-1) bs fs append)
      else nextCutoffs H fuel count bs fs append

private def trialCutoffs (b H : ℕ) (xs : List ℕ) : List ℕ :=
  let groups := initial b H xs 1 []
  (b+1) :: nextCutoffs H (128*(groups.length+1)) 12 (MathFleet.W406.ProofSort.sort Nat.ble groups) [] []

`;
 const lo=src.indexOf('private def firstAdmissible'),hi=src.indexOf('/-- Recover one numerical witness',lo);
 const lower=`/- Every singleton support must pay for its first relevant candidate. A failed
lower budget lets the search skip recovery of all other support prices. -/
private def singletonCharge (z H M floor f : ℕ) : ℕ :=
  let v := 2*f
  let lower := v*2^((ceilQuot (z+1) v).log2)
  let q := firstCandidate H (2*M) floor 128 (if lower ≤ z then 2*lower else lower)
  if q=0 then floor else ceilQuot (2*M) (q-1)

private def firstAdmissible (priceAt : ℕ → Charges) (b D K H M floor : ℕ) (xs : List ℕ) :
    List ℕ → Charges
  | [] => priceAt (b+1)
  | z::zs =>
    let need := xs.foldl (fun a f => a+singletonCharge z H M floor f) 0
    if MathFleet.W406.PositiveNat.budget 0 D K ⟨z,H,exponent z,M,0,[need]⟩ then
      let q := priceAt z
      if MathFleet.W406.PositiveNat.budget 0 D K
          ⟨q.cutoff,q.horizon,q.exponent,q.denominator,q.rate,q.numerators⟩ then q
      else firstAdmissible priceAt b D K H M floor xs zs
    else firstAdmissible priceAt b D K H M floor xs zs

`;
 let out=src.slice(0,at)+stream+src.slice(at,lo)+lower+src.slice(hi);
 const was='firstAdmissible (fun j => priceAt (cutoffAfter b c H j xs)) D (twice/2) 13 0';
 if(!out.includes(was))throw Error("Missing complete policy");
 return out.replace(was,'firstAdmissible priceAt b D (twice/2) H scale floor xs (trialCutoffs b H xs)');
}
module.exports={strengthenSearch};
