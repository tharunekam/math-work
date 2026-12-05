"use strict";
function circleHalf(weights, d) {
  const n=3*d-1, sum=a=>a.reduce((u,v)=>u+v,0n);
  if (d<2 || weights.length!==n || weights.some(x=>typeof x!=="bigint" || x<0n)) throw Error("invalid weights");
  const w=weights.map(x=>2n*x), W=sum(w);
  const window=(i,k)=>sum(Array.from({length:k},(_,j)=>w[(i+j)%n]));
  if (W===0n || w.some((_,i)=>5n*window(i,d)>2n*W)) return null;
  const t=w.map((x,i)=>x*(5n*x+10n*window(i+1,d-1)-3n*W));
  const degreeCost=sum(w.map((x,i)=>x*window(i+d,d)));
  if (2n*sum(t)!==4n*W*W-10n*degreeCost || sum(t)<0n) throw Error("total charge");
  let a=0, least=0n, partial=0n;
  for (let i=0;i<n-1;i++) {partial+=t[i];if (partial<least){a=i+1;least=partial}}
  const s=w.map(()=>0n);let rem=W/2n,l=0;
  while (rem>w[(a+l)%n]) {const z=(a+l)%n;s[z]=w[z];rem-=s[z];l++}
  s[(a+l)%n]=rem;
  if (l<d || l>=2*d || sum(s)!==W/2n || s.some((v,i)=>v<0n || v>w[i])) throw Error("invalid interval");
  const u=window(a,l-d+1), charge=sum(Array.from({length:l-d+1},(_,i)=>t[(a+i)%n]));
  let e=0n;
  for (let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(j-i>=d && j-i<2*d)e+=s[i]*s[j];
  if (charge<0n || 50n*e!==W*W-(5n*u-W)**2n-5n*charge || 50n*e>W*W) throw Error("invalid energy");
  return {start:a,lastOffset:l,selection:s,unorderedEnergy:e};
}
function certify() {
  const counts={};let seed=10381687;
  function rand(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed}
  for (let d=2;d<=12;d++) {
    const n=3*d-1; let tested=0,inRange=0;
    for(let k=0;k<500;k++){
      const w=Array.from({length:n},()=>BigInt(rand()%101));tested++;
      if (circleHalf(w,d))inRange++;
    }
    const equal=Array.from({length:n},()=>1n);
    if (!circleHalf(equal,d))throw Error("missing uniform half");
    counts[d]={tested,inRange,uniform:true};
  }
  return counts;
}
if (typeof module!=="undefined") module.exports={circleHalf,certify};
if (typeof require!=="undefined" && require.main===module) console.log(JSON.stringify(certify(),null,2));
