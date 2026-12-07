"use strict";
const fs=require("node:fs");
const crypto=require("node:crypto");
const sha=s=>crypto.createHash("sha256").update(s).digest("hex");
const original=fs.readFileSync(process.argv[2],"utf8");
if(sha(original)!=="b25165e25947a0624c6fb4ac1fffc1bbdeea1f0d34818b0d3acabb77973ddf08") throw Error("Changed source");
const wrap=function includeOuter(source){
const expected=`  let scale := priceScale D xs
  if mode = 3 then
    (⟨z,H,scale,(explicitPrices[next%64]?).getD []⟩, next/64)
  else
    let a := recoverPrices xs z H scale (if mode = 0 then 0 else mode+1)
    (⟨z,H,scale,a⟩,next)`;
const replacement=`  let scale := priceScale D xs
  let pack := fun (a : List ℕ) =>
    let shorter := MathFleet.W406.PositiveNat.lowerHorizon 0 D (3*xs.prod)
      ⟨z,H,MathFleet.W406.PositiveNat.exponentAt z,scale,0,a⟩
    (⟨shorter.cutoff,shorter.horizon,shorter.denominator,shorter.numerators⟩ : LocalPrices)
  if mode = 3 then
    (pack ((explicitPrices[next%64]?).getD []), next/64)
  else
    let a := recoverPrices xs z H scale (if mode = 0 then 0 else mode+1)
    (pack a,next)`;
if(source.split(expected).length!==2)throw Error("Expected one original prime-61 price reader");
return source.replace(expected,replacement);
};
const final=wrap(original);
if(sha(final)!=="59917ce04ef204dcd4ff7552c0b84d415bf09101a6fd1ecc05817a3c857ba158") throw Error("Changed result");
fs.writeFileSync(process.argv[3],final);
