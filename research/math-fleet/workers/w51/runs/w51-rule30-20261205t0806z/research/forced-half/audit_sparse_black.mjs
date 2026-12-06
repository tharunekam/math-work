import assert from 'node:assert/strict';

const F=n=>(n>>1n)^(n|(2n*n+1n));
function physical(n,cap){for(let t=0;t<=cap;t++){if(n&1n)return t;n=F(n);}throw Error('deadline exceeded');}
let finiteRows=0,sharpRows=0,ticks=0,extrema=0;
for(let n=0;n<262144;n++){
  let w=0;
  for(let j=n;j>0;j&=j-1)w++;
  const t=physical(BigInt(n),2*w+1);ticks+=t;
  const extremal=(2n*((4n**BigInt(w))-1n))/3n;
  assert.notEqual(t,2*w);
  assert.equal(t>=2*w,BigInt(n)===extremal);
  if(t===2*w+1)extrema++;
  finiteRows++;
}
let alternating=0n;
for(let r=0;r<=512;r++){
  assert.equal(physical(alternating,2*r+1),2*r+1);
  ticks+=2*r+1;sharpRows++;
  alternating|=1n<<BigInt(2*r+1);
}
console.log(JSON.stringify({finiteRows,sharpRows,ticks,extrema},null,2));
