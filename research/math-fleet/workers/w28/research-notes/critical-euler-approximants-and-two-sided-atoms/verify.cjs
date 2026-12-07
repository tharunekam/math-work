"use strict";
const assert=require("node:assert/strict");
function prime(n) {
  if(n<2||!Number.isSafeInteger(n)) return false;
  for(let d=2;d*d<=n;d++) if(n%d===0) return false;
  return true;
}
function nextPrime(n) { let k=Math.ceil(n);while(!prime(k))k++;return k; }
function prevPrime(n) { let k=n-1;while(!prime(k))k--;return k; }
function phi(n) {
  let p=n,r=n;for(let d=2;d*d<=p;d++) if(p%d===0){r-=r/d;while(p%d===0)p/=d;}
  return p>1?r-r/p:r;
}
function gcd(a,b) {while(b){const r=a%b;a=b;b=r;}return a;}
function reduced(a,b) {const d=gcd(a,b);return [a/d,b/d];}
const rows=[];let allPairs=0,comparedSiblings=0;
for(const v of [35,55,77,143,221,323]) {
  const V=BigInt(v),T=BigInt(phi(v));
  const Q=Number(T)*Math.log(v),lo=Math.ceil(Q),hi=Math.floor(Q+Q/Math.log(Q));
  const candidates=[];
  for(let p=nextPrime(lo);p<=hi;p=nextPrime(p+1)) {
    const q=prevPrime(p);if(q<lo||p-q>30) continue;
    allPairs++;
    const P=BigInt(p),J=BigInt(q);
    const S=nextPrime(Number(T)*(p-1)*Math.log(v*p)),U=BigInt(S);
    const upNum=T*(P-1n),upDen=V*P,lowNum=T*(J-1n),lowDen=V*J;
    const xNum=upNum*(U-1n), xDen=upDen*U;
    // Distinct prime labels, exact upper/lower offsets, displacement.
    assert(gcd(V,P*J*U)===1n && P!==J && J!==U && U!==P);
    assert(upNum*xDen>xNum*upDen && lowNum*xDen<xNum*lowDen);
    assert((upNum*lowDen-lowNum*upDen)===T*V*(P-J));
    const relRight=reduced((upNum*xDen-xNum*upDen)*U,upDen*xNum);
    assert(relRight[0]===U && relRight[1]===U-1n);
    // Replace the input bit p by the input bit q in a common finite cylinder.
    // The exact ratio of probabilities for the q-cylinder to the p-cylinder equals (p-1)/(q-1).
    const totalOther=[2,3,5,7,11,13].filter(k=>k!==p&&k!==q)
        .reduce((n,k)=>n*BigInt(v%k===0?1:k-1),1n);
    const pMaskWeight=totalOther*(J-1n),qMaskWeight=totalOther*(P-1n);
    assert(qMaskWeight*(J-1n)===pMaskWeight*(P-1n));
    candidates.push({p,q,s:S,upNum,upDen,xNum,xDen});
  }
  for(let i=0;i<candidates.length;i++) for(let j=i+1;j<candidates.length;j++) {
    const a=candidates[i],b=candidates[j];
    if(b.p-a.p<10) continue;
    assert(a.upNum*b.xDen<b.xNum*a.upDen);
    comparedSiblings++;
  }
  const a=candidates[0];if(a) rows.push({v,p:a.p,q:a.q,firstFollowingPrime:a.s,
    signedGap:a.p-a.q,finiteRatio:reduced(a.xNum,a.xDen).map(String)});
}
assert(allPairs>40&&comparedSiblings>20);
console.log(JSON.stringify({allPairs,comparedSiblings,representatives:rows},null,2));
