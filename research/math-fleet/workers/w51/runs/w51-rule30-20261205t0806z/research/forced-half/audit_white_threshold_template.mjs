import assert from 'node:assert/strict';

const ray=(j,i)=>Number(j<=i && (i===j||i%2===0));
const tick=(x,b)=>(x>>1n)^(x|((x<<1n)+BigInt(b)));
function ord(x){if(x<0n)x=-x;assert.notEqual(x,0n);let n=0;while(x%2n===0n){x/=2n;n++;}return n;}
function bits(n,i){return Number((n>>BigInt(i))&1n);}
let comparisons=0,dynamic=0,rays=0,extreme=0,largest=0;
for(let j=0;j<=127;j++){
  const initial=Array.from({length:384},(_,i)=>ray(j,i));
  let row=initial;
  for(let t=0;t<160;t++){
    for(let i=0;i<160;i++){
      assert.equal(row[i],ray(Math.max(0,j-t),i));
      rays++;
    }
    assert.equal(row[0],Number(j<=t));
    row=Array.from({length:row.length-1},(_,i)=>row[i+1]^(row[i]|(i===0?0:row[i-1])));
  }
}
const inputs=[...Array(8191).keys()].map(q=>BigInt(q+1));
for(let h=0;h<=70;h+=3)for(let l=1;l<=55;l+=5){
  const target=3n*2n**BigInt(l),adjust=(h%2===0?2n:1n);
  let v=((target-adjust)/3n);
  for(let i=0;i<3;i++)inputs.push((2n*(v+BigInt(i))+1n)*2n**BigInt(h));
}
for(const n of inputs){
  const h=ord(n),v=((n>>BigInt(h))-1n)/2n, l=ord(3n*v+(h%2===0?2n:1n));
  const word=[];
  let row=n;
  for(let i=0;i<=h+1+l;i++){word.push(Number(row&1n));row=tick(row,0);dynamic++;}
  const thresholds=new Set([...Array(19).keys(),h,h+1,h+37]);
  for(const j of thresholds){
    const k=h===j?h+1+l:Math.min(h,j);
    assert.equal(ord(3n*n+(-2n)**BigInt(j)),k);
    assert.equal(word.findIndex((b,i)=>b!==Number(i>=j)),k);
    for(let i=0;i<k;i++)assert.equal(bits(n,i),ray(j,i));
    assert.notEqual(bits(n,k),ray(j,k));
    largest=Math.max(largest,k);comparisons++;
    if(h>=20||l>=20)extreme++;
  }
}
console.log(JSON.stringify({inputs:inputs.length,rays,comparisons,dynamic,extreme,largest},null,2));
