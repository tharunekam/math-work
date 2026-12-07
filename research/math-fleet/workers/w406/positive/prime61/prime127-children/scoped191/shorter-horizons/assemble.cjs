"use strict";
const fs = require("node:fs");
function shortenZeroHorizon(source){
  const before="/-- Decode one nonterminal row. Positive-three greedy prices are supplied by the caller. -/";
  const policy=`/-- Lower the horizon of a zero-three row when its repriced budget remains strict. -/
private def shortenZeroHorizon (twice D : ℕ) (p : Charges) : Charges :=
  let choose := fun (factor : ℕ) =>
    let h := max 2 (p.horizon / factor)
    let m := p.denominator
    let floor := ceilQuot (2*m) (h-1)
    let costs := p.numerators.map (fun a => max a floor)
    let t := max 2097153 (min h (6*p.cutoff-1))
    let e := 3*(2^p.exponent-2)
    let unit := 2^100
    let valid := twice*((e*m+8*t*m+costs.sum*t*e)*unit+t*e*m) < (twice-D)*t*e*m*unit
    (decide valid,{p with horizon := h, rate := max floor p.rate, numerators := costs})
  let first := choose 32
  if first.1 then first.2 else
    let second := choose 8
    if second.1 then second.2 else p

`;
  const old="  (⟨z,H,exponent z,scale,rate,a⟩,{r with bit := afterBit})";
  const replacement="  let p : Charges := ⟨z,H,exponent z,scale,rate,a⟩\n  (if c=0 then shortenZeroHorizon twice D p else p,{r with bit := afterBit})";
  if(source.split(before).length!==2||source.split(old).length!==2)throw Error("Historical stream decoder differs");
  return source.replace(before,policy+before).replace(old,replacement);
}
fs.writeFileSync(process.argv[3],shortenZeroHorizon(fs.readFileSync(process.argv[2],"utf8")));
