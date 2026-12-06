'use strict';
const assert = require('node:assert/strict');

function valuation2(n) {
  let value=0;
  while(n%2===0){ n/=2; value++; }
  return value;
}
function factorialValuation(n) {
  let value=0;
  for(let q=Math.floor(n/2);q;q=Math.floor(q/2)) value+=q;
  return value;
}
function falling(x,d) {
  let result=1n;
  for(let i=0;i<d;i++) result*=BigInt(x-i);
  return result;
}
function ratioResidue(K,g) {
  const mod=1n<<BigInt(1+valuation2(g));
  let odd=1n;
  for(let i=0;i<g;i++) {
    const a=K+i;
    odd=odd*BigInt(a/2**valuation2(a))%mod;
  }
  return Number(odd);
}
function replay() {
  const rows=[];
  for(let A=4;A<=10;A++){
    const K=2**A,smallerOrdinary=[],smallerExceptional=[];
    for(let g=2;g<K;g+=2)for(const smallOrd of [true,false]){
      if((smallOrd && A%2===0) || ratioResidue(K,g)!==1) continue;
      const k=smallOrd?K-1:K+g-1, j=smallOrd?K+g-3:K-3;
      const p=smallOrd?j:k, q=smallOrd?k:j, x=Math.max(1000,p+(smallOrd?4:2));
      const upper=smallOrd?factorialValuation(j+2)-factorialValuation(k)
                           :2+factorialValuation(k)-factorialValuation(j+2);
      if(falling(x,p-q)<(1n<<BigInt(q+upper))) (smallOrd?smallerOrdinary:smallerExceptional).push(g);
    }
    rows.push({K,smallerOrdinary,smallerExceptional});
  }
  const smallGapControls=[];
  for(let g=2;g<=18;g+=2) {
    const cutoff=Math.max(4,Math.floor(Math.log2(g-1))+valuation2(g)+1);
    const residues=[];
    for(let A=4;A<=cutoff;A++) if(g<2**A) residues.push([A,ratioResidue(2**A,g)]);
    // Beyond cutoff the residue is the stripped factorial of g-1.
    let factorial=falling(g-1,g-1);while(factorial%2n===0n) factorial/=2n;
    const stable=Number(factorial%(1n<<BigInt(1+valuation2(g))));
    assert.equal(residues.at(-1)[1],stable);
    smallGapControls.push({g,cutoff,residues,stable});
  }
  assert.deepEqual(rows.slice(0,5).map(x=>[x.smallerOrdinary,x.smallerExceptional]),
    [[[],[]],[[2],[]],[[],[2]],[[2],[2]],[[],[2,20,22]]]);
  assert.deepEqual(smallGapControls.slice(1).flatMap(x=>x.residues.filter(q=>q[1]===1).map(q=>[q[0],x.g])),
    [[4,10],[5,12],[4,14],[5,18]]);
  return {smallOrders:rows,smallGapControls};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay()));
