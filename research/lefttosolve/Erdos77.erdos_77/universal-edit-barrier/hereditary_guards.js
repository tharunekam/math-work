'use strict';

function choose(n, k) {
  if (k < 0 || k > n) return 0n;
  let c = 1n;
  for (let j=1; j <= Math.min(k,n-k); j++) c = c*BigInt(n-j+1)/BigInt(j);
  return c;
}
function popcount(x) {
  let count=0;
  while (x) { x &= x-1; count++; }
  return count;
}
let minorityRatioCases=0;
for (let s=2; s<=192; s++) {
  if (choose(s*s,s)*2n**BigInt(s+1)<choose(2*s*s,s)) throw Error('majority sampling '+s);
  minorityRatioCases++;
}
let rectangleMasks=0;
for (const [a,b] of [[1,5],[2,3],[2,4],[3,4]]) {
  const samples=[];
  for (let cols=0; cols<(1<<b); cols++) if(popcount(cols)===a) {
    let lifted=0;
    for(let i=0;i<a;i++) lifted |= cols << (b*i);
    samples.push(lifted);
  }
  for(let mask=0;mask<(1<<(a*b));mask++) {
    const twiceCount=samples.reduce((sum,sample)=>sum+popcount(mask&sample),0);
    if(BigInt(twiceCount)!==BigInt(popcount(mask))*choose(b-1,a-1)) throw Error('rectangle');
    rectangleMasks++;
  }
}
let dyadicOrders=0;
for(let d=1; d<=4096; d++) {
  const s=BigInt(Math.max(1024,1+128*(d+1)));
  const D=BigInt(d);
  if(128n*s*(D+1n)>s*(s-1n) || 128n*s*(D+1n)>s*s) throw Error('entropy '+d);
  dyadicOrders++;
}
let wordSphereCases=0;
for(let m=0;m<=15;m++) {
  const centers=Array.from(new Set([0,(1<<m)-1,0x5555&((1<<m)-1),0x1dd9&((1<<m)-1)]));
  for(const center of centers){
    const actual=Array(m+1).fill(0);
    for(let w=0;w<(1<<m);w++) actual[popcount(w^center)]++;
    for(let h=0;h<=m;h++) {
      if(BigInt(actual[h])!==choose(m,h)) throw Error('word sphere');
      wordSphereCases++;
    }
  }
}
console.log(JSON.stringify({minorityRatioCases,rectangleMasks,dyadicOrders,wordSphereCases},null,2));
