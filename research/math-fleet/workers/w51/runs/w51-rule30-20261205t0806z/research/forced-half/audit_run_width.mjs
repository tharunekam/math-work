import assert from 'node:assert/strict';
const tick=n=>(n>>1n)^(n|(2n*n+1n));
const size=n=>n.toString(2).length-1;
let tested=0,physicalUpdates=0;
for(let d=0;d<=160;d++) {
  const base=(((d%2===0?5n:1n)<<BigInt(d))-2n)/3n;
  for(const q of [0n,...Array.from({length:129},(_,k)=>1n<<BigInt(k)),...Array.from({length:129},(_,k)=>(2n<<BigInt(k))-1n)]) {
    let n=(q<<BigInt(d+1))+base;
    for(let j=0;j<=d;j++){n=tick(n);physicalUpdates++;}
    const expected=q>0n?size(q)+2*(d+1):(d%2===0?2*d+1:2*d-1);
    assert.equal(size(n),expected);
    tested++;
  }
}
console.log(JSON.stringify({tested,physicalUpdates},null,2));
