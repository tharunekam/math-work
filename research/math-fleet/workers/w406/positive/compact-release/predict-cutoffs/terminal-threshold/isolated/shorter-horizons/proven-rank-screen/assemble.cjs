"use strict";
const fs=require("node:fs");
const {addRecordedHints}=require("../recorded-cutoffs/assemble.cjs");
function skipImpossibleCutoffs(source){
 const pos=source.indexOf('end MathFleet.W114.Stream47',source.indexOf('def cutoffAfter'));
 const lo=source.indexOf('private def firstAdmissible'),hi=source.indexOf('/-- Recover one numerical witness',lo);
 if(pos<0||lo<=pos||hi<=lo)throw Error("Original cutoff parser does not match");
 const stream="/- Advance all supported prime candidates in increasing order. Each candidate\nbelow an accepted cutoff is visited once. -/\nprivate def nextCutoffs (H : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ\n  | 0, _, _, _, _ => [0]\n  | fuel+1, count, base, pending, reverse =>\n    let (front,back) := if pending.isEmpty then (reverse.reverse,[]) else (pending,reverse)\n    let pick := match base, front with\n      | [], [] => none\n      | q::qs, [] => some (q,qs,[])\n      | [], q::qs => some (q,[],qs)\n      | q::qs, r::rs => if q ≤ r then some (q,qs,front) else some (r,base,rs)\n    match pick with\n    | none => [0]\n    | some (q,bs,fs) =>\n      let next := 2*q+1\n      let append := if next ≤ H then next::back else back\n      if eligible q then\n        (q+1) :: (if count ≤ 1 then [] else nextCutoffs H fuel (count-1) bs fs append)\n      else nextCutoffs H fuel count bs fs append\n\nprivate def trialCutoffs (b H : ℕ) (xs : List ℕ) : List ℕ :=\n  let groups := initial b H xs 1 []\n  (b+1) :: nextCutoffs H (128*(groups.length+1)) 12 (MathFleet.W406.ProofSort.sort Nat.ble groups) [] []\n\n";
 const policy=`/-- A selected nonempty zero-three support must pay at least 2/(q−1).
At a strict price row the total charge is less than (twice−D)/twice.
Skip cutoff trials already contradicted by that necessary condition. -/
private def afterForced (cap : ℕ) (keep : List ℕ) : List ℕ → List ℕ
  | [] => keep
  | z::zs =>
    if z=0 ∨ cap+1<z then keep
    else if (z &&& (z-1))=0 then afterForced cap keep zs
    else afterForced cap (z::zs) zs

private def firstAdmissible (priceAt : ℕ → Charges) (D K H defaultZ : ℕ) :
    List ℕ → Charges
  | [] => priceAt defaultZ
  | trial::rest =>
    let q := priceAt (if trial=0 then H else trial)
    if MathFleet.W406.PositiveNat.budget 0 D K
        ⟨q.cutoff,q.horizon,q.exponent,q.denominator,q.rate,q.numerators⟩ then q
    else firstAdmissible priceAt D K H defaultZ rest

`;
 const old="firstAdmissible (fun j => priceAt (cutoffAfter b c H j xs)) D (twice/2) 13 0";
 const replacement=`let cutoffs := trialCutoffs b H xs
      let cap := 2*twice/(twice-D)+1
      let candidates := if cap≤b then cutoffs else afterForced cap cutoffs cutoffs.tail
      firstAdmissible priceAt D (twice/2) H (b+1) candidates`;
 if(source.split(old).length!==2)throw Error("No unique cutoff search");
 return (source.slice(0,pos)+stream+source.slice(pos,lo)+policy+source.slice(hi)).replace(old,replacement);
}
function markEndOfForcedRange(source) {
 const lo=source.indexOf("private def nextCutoffs"),hi=source.indexOf("end MathFleet.W114.Stream47",lo);
 if(lo<0||hi<=lo)throw Error("Missing ordered cutoff stream");
 let part=source.slice(lo,hi);
 part=part.replace("private def nextCutoffs (H : ℕ) : ℕ → ℕ → List ℕ", "private def nextCutoffs (H : ℕ) : ℕ → ℕ → ℕ → List ℕ")
   .replace("| 0, _, _, _, _ => [0]","| 0, _, _, _, _, _ => [0]")
   .replace("| fuel+1, count, base, pending, reverse =>","| fuel+1, cap, count, base, pending, reverse =>")
   .replace("      if eligible q then\n        (q+1) :: (if count ≤ 1 then [] else nextCutoffs H fuel (count-1) bs fs append)\n      else nextCutoffs H fuel count bs fs append",`      let mark := cap != 0 && Nat.blt cap q
      let nextCap := if mark then 0 else cap
      let tail := if eligible q then
          (q+1) :: (if count ≤ 1 then [] else nextCutoffs H fuel nextCap (count-1) bs fs append)
        else nextCutoffs H fuel nextCap count bs fs append
      if mark then 1::tail else tail`)
   .replace("private def trialCutoffs (b H : ℕ)", "private def trialCutoffs (b H cap : ℕ)")
   .replace("(128*(groups.length+1)) 12","(128*(groups.length+1)) cap 12");
 if(!part.includes("if mark then 1::tail else tail"))throw Error("Missing candidate marker");
 let out=source.slice(0,lo)+part+source.slice(hi);
 out=out.replace("if z=0 ∨ cap+1<z then keep","if z≤1 ∨ cap+1<z then keep")
    .replace("  | trial::rest =>\n    let q :=", "  | trial::rest =>\n    if trial=1 then firstAdmissible priceAt D K H defaultZ rest else\n    let q :=")
    .replace("let cutoffs := trialCutoffs b H xs\n      let cap := 2*twice/(twice-D)+1","let cap := 2*twice/(twice-D)+1\n      let cutoffs := trialCutoffs b H (if cap≤b then 0 else cap) xs");
 const start=out.indexOf("    if trial=1 then firstAdmissible"),end=out.indexOf("\n\n",start);
 if(start<0||end<0)throw Error("Missing price trial marker guard");
 const lines=out.slice(start,end).split("\n");
 out=out.slice(0,start)+[lines[0],...lines.slice(1).map(s=>"  "+s)].join("\n")+out.slice(end);
 return out;
}
const [src,old,candidates,output]=process.argv.slice(2);
const source=fs.readFileSync(src,"utf8"),originals=JSON.parse(fs.readFileSync(old,"utf8")).selected,rows=JSON.parse(fs.readFileSync(candidates,"utf8"));
const changed=s=>markEndOfForcedRange(skipImpossibleCutoffs(s));
const extra=Buffer.byteLength(changed(source))-Buffer.byteLength(source);
const result=addRecordedHints(source,originals,rows,524240-extra);
const final=changed(result.source);
if(Buffer.byteLength(final)!==524239||result.added.length!==11276)throw Error("Registered cutoff table input differs");
fs.writeFileSync(output,final);
