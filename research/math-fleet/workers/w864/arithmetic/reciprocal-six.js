'use strict';

function gcd(a,b) {while(b!==0n) [a,b]=[b,a%b]; return a;}
function reciprocal(last) {
  const C=3n**1296n-1n, floor=33333333333n;
  let checked=0,bestLower=0n,bestC=0;
  const possible=[];
  // D=1+cL=1 mod 8 and L odd, so c runs through the multiples of eight.
  for(let j=8;j<=last;j+=8) {
    const c=BigInt(j),half=c/2n;
    const W=half**4n+81n;
    // c^4+1296=16W and D is odd. W itself is odd throughout this loop.
    const G=gcd(C%W,W);
    ++checked;
    const upper=(G-1n)/c;
    if(upper>bestLower) {bestLower=upper;bestC=j;}
    if(upper>floor) possible.push({c:j,G:G.toString()});
  }
  return {last,checked,bestLower:bestLower.toString(),bestC,possible};
}
if(require.main===module) console.log(JSON.stringify(reciprocal(10000000),null,2));
