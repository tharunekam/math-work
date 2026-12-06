import assert from 'node:assert/strict';

function high(d,q) {
  const b=d%2===0 ? 1n : 0n;
  return q ^ ((2n*q+b) | (4n*q+3n*b));
}
function burst(d,q) {
  for(let i=d;i>=0;i--) q=high(i,q);
  return q;
}
function reverseAt(d,y,k) {
  let q=0n;
  for(let j=0n;j<BigInt(k);j++) {
    if(((burst(d,q)^y)>>j)&1n) q|=1n<<j;
  }
  return q;
}
let completeMaps=0,uniqueTargets=0,physicalSteps=0;
for(let d=0;d<=16;d++)for(let k=0;k<=12;k++) {
  const size=2**k,mask=BigInt(size-1);
  const byTarget=new Array(size).fill(-1);
  const base=(((d%2===0 ? 5n : 1n)<<BigInt(d))-2n)/3n;
  for(let q=0;q<size;q++) {
    let physical=(BigInt(q)<<BigInt(d+1))+base;
    for(let t=0;t<=d;t++) {
      physical=(physical>>1n) ^ (physical|(2n*physical+1n));
      physicalSteps++;
    }
    const y=Number(physical&mask);
    assert.equal(byTarget[y],-1);
    byTarget[y]=q;
  }
  for(let y=0;y<size;y++){
    assert.equal(reverseAt(d,BigInt(y),k),BigInt(byTarget[y]));
    uniqueTargets++;
  }
  completeMaps++;
}
console.log(JSON.stringify({completeMaps,uniqueTargets,physicalSteps},null,2));
