"use strict";
const fs=require("node:fs");
const crypto=require("node:crypto");
const input=fs.readFileSync(process.argv[2],"utf8");
const sha=s=>crypto.createHash("sha256").update(s).digest("hex");
if(sha(input)!=="6c6b773f36b275e31791ea7756a2b4df94e3e41f1844330905eb9e1360c9010f") throw Error("Unexpected original terminal-pruned source");
const construct=(input)=>{
const anchor="def check (comp : Nat → Bool) (b c D : Nat) (xs : List Nat) (p : Prices) : Bool :=";
if(input.split(anchor).length!==2)throw Error("Missing unique arithmetic input");
const code=`/-- Preserve the decoded cutoff and use a shorter horizon when the original
integer budget permits raising every price to its new floor. -/
def lowerHorizon (c D K : Nat) (p : Prices) : Prices :=
  let atDivisor := fun (divisor : Nat) =>
    let h := max 2 (p.horizon / divisor)
    let floor := (2*p.denominator+h-2)/(h-1)
    { p with horizon := h, rateNum := max floor p.rateNum,
      numerators := p.numerators.map (fun a => max floor a) }
  let first := atDivisor 32
  if budget c D K first then first else
    let second := atDivisor 8
    if budget c D K second then second else p

`;
const old=`  (selected,r)

end MathFleet.W114.Stream47`;
const replacement=`  let shorter := MathFleet.W406.PositiveNat.lowerHorizon c D (twice/2)
    ⟨selected.cutoff,selected.horizon,selected.exponent,selected.denominator,
      selected.rate,selected.numerators⟩
  (⟨shorter.cutoff,shorter.horizon,shorter.exponent,shorter.denominator,
    shorter.rateNum,shorter.numerators⟩,r)

end MathFleet.W114.Stream47`;
if(input.split(old).length!==2)throw Error("Ambiguous stream policy seam");
return input.replace(anchor,code+anchor).replace(old,replacement);
};
const result=construct(input);
if(sha(result)!=="b25165e25947a0624c6fb4ac1fffc1bbdeea1f0d34818b0d3acabb77973ddf08") throw Error("Unexpected complete proof digest");
fs.writeFileSync(process.argv[3],result);
