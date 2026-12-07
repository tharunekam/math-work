"use strict";

const {inverseWord,forwardWord} = require("./quartic-phase-400.cjs");

function insist(condition, message) {
  if (!condition) throw new Error(message);
}

const Yclass = [];
for (let s=2; s<202; s+=5) Yclass.push((s*(s+1)/2)%100);
const tails = [...new Set(Yclass)].sort((a,b)=>a-b);
const rhoClasses = [];
for (let rho=1; rho<160; rho+=2) {
  const r=5*rho, t=(9-r*r)/8, a0=((t%10)+10)%10;
  const {unsigned}=forwardWord((t-a0)/10,a0);
  if (tails.includes(unsigned%100)) rhoClasses.push(rho);
}
insist(rhoClasses.every(rho=>rho%5===2 || rho%5===3),"unexpected root modulo five");

const caps=[], bound=94000000n, g=2000n;
for (let C=1; C<=38; ++C) {
  if (C%2 || C%5===0) continue;
  const s3=400n*BigInt(C);
  const elementaryCap=9025n*s3**4n/(16n*g**3n);
  if (elementaryCap<=bound) continue;
  const want=8*C*C;
  const inverse=inverseWord(want,8).filter(w=>
    w.signed%8===0 && Math.abs(w.signed/8)%2===1 && (w.signed/8)%5!==0
  ).map(w=>[w.signed/8,w.digit]);
  const forward=[];
  for (let V=-C*C; V<=C*C; ++V) {
    if (V%2===0 || V%5===0) continue;
    for (let lower=0; lower<=9; ++lower) {
      const w=forwardWord(8*V,lower);
      if (w.digit===8 && w.unsigned===want) forward.push([V,lower]);
    }
  }
  const sort=rows=>rows.sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
  insist(JSON.stringify(sort(inverse))===JSON.stringify(sort(forward)),"opposite high walks disagree");
  if (C<38) insist(inverse.length===0,"unexpected smaller leading path");
  caps.push({C,unsignedTop:want,possibleSignedCoefficientsAndLowerDigits:inverse});
}
const lastCaps=9025n*6000n**4n/(16n*g**3n);
insist(lastCaps<=bound, "elementary cap does not exclude all small coefficients");
console.log(JSON.stringify({priorRootLowerBound:Number(bound),maximumRootForLeading6000:Number(lastCaps),
  triangularSuffixesForFiveDividingY:tails,permittedRhoModulo160:rhoClasses,
  remainingTopWords:caps,excludedBelow:15200},null,2));
