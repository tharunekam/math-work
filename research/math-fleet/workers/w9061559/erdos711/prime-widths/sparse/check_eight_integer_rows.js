"use strict";
// Equality case for eight 3-term rows in a support of seven sites.
// Values are numerators over a single exact denominator.
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
let denominator=1;
const denominators=[];
for(let j=1;j<=6;j++)for(let i=0;i<j;i++){
  const d=2**j-2**i;
  denominators.push(d);
  denominator=denominator/gcd(denominator,d)*d;
}
const candidates=new Set([0]);
for(const d of denominators)for(let a=1;a<d;a++)
  candidates.add(a*(denominator/d));
function orbit(y){
  const points=new Set();
  while(!points.has(y)){points.add(y);y=2*y%denominator;}
  return [...points];
}
const seed=[0,denominator/2], sets=new Map([[seed.join(","),seed]]);
for(let extra=0;extra<4;extra++)for(const current of [...sets.values()]) {
  for(const y of candidates) {
    const S=[...new Set([...current,...orbit(y)])].sort((a,b)=>a-b);
    if(S.length<=6) sets.set(S.join(","),S);
  }
}
const histogram={};
for(const s of sets.values())if(s.length===6){
  const sites=[...s,denominator], support=new Set(sites), steps=new Set();
  if(!s.every(x=>support.has(2*x%denominator)))throw Error("set not closed");
  for(const a of sites)for(const b of sites)
    if(b>a&&support.has(2*b-a))steps.add(b-a);
  histogram[steps.size]=(histogram[steps.size]||0)+1;
}
const sixSets=Object.values(histogram).reduce((a,b)=>a+b,0);
if(denominator!==312480 || sixSets!==69 || Object.keys(histogram).some(k=>+k>6))
  throw Error("unexpected equality case");
console.log(JSON.stringify({denominator,candidatePoints:candidates.size,
  invariantSetsOfAllSizes:sets.size,invariantSetsOfSizeSix:sixSets,histogram},null,2));
