import assert from 'node:assert/strict';

const tick=(n,b)=>(n>>1n)^(n|(2n*n+BigInt(b)));
const bit=d=>d%2===0 ? 1n : 0n;
const high=(d,q)=>q^((2n*q+bit(d))|(4n*q+3n*bit(d)));
const residue=d=>(((d%2===0?5n:1n)<<BigInt(d))-2n)/3n;
function sampleNext(d,g,n) {
  let q=n>>BigInt(d+1);
  for(let j=d;j>=0;j--)q=high(j,q);
  for(let i=0;i<=g;i++)q=tick(q,0);
  return q;
}
function order(n) {
  let x=3n*n+2n,d=0;
  while(!(x&1n)){x>>=1n;d++;}
  return d;
}
let seeds=0,completeCycles=0,physicalTicks=0,matchedCycles=0,largestCycle=0;
const maximum=[];
for(let d=0;d<12;d++)for(let g=0;g<12;g++){
  const length=d+g+2, r=residue(d),m=(1n<<BigInt(d+1))-1n;
  let latest=0,example=0;
  for(let i=0;i<1024;i++){
    let n=BigInt(i),sample=n;
    for(let k=0;k<=100;k++){
      assert.equal(n,sample);
      let first=-1;
      const orderAtStart=order(n);
      const matched=(sample&m)===r;
      for(let t=0;t<length;t++){
        const on=t<=d,next=(t+1)%length<=d;
        if(on && ((n&1n)===1n)===next && first===-1)first=t;
        n=tick(n,on?1:0);physicalTicks++;
      }
      completeCycles++;
      assert.equal(first===-1,matched);
      if(!matched){
        assert.equal(first,Math.min(orderAtStart,d));
        if(k>latest){latest=k;example=i;}
        largestCycle=Math.max(largestCycle,k);break;
      }
      matchedCycles++;
      sample=sampleNext(d,g,sample);
      assert.equal(n,sample);
      assert(k<100);
    }
    seeds++;
  }
  maximum.push({d,g,latest,seed:example});
}
console.log(JSON.stringify({seeds,completeCycles,matchedCycles,physicalTicks,largestCycle,maximum},null,2));
