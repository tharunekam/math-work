import assert from 'node:assert/strict';

const origin=128,edge=260,steps=72;
const at=(row,pos)=>Number((row>>BigInt(origin+pos))&1n);
function west(row,c) {
  let n=0n;
  for(let x=-origin;x<c;x++)n=2n*n+BigInt(at(row,x));
  return n;
}
function update(row){
  let y=0n;
  for(let b=1;b<edge;b++){
    const a=Boolean((row>>BigInt(b-1))&1n);
    const m=Boolean((row>>BigInt(b))&1n);
    const c=Boolean((row>>BigInt(b+1))&1n);
    if(a!==(m||c))y|=1n<<BigInt(b);
  }
  return y;
}
const base=d=>(((d%2===0?5n:1n)<<BigInt(d))-2n)/3n;
function burst(d,q){
  for(let j=d;j>=0;j--){
    const b=BigInt(j%2===0);
    q^=(2n*q+b)|(4n*q+3n*b);
  }
  return q;
}
let samples=0,singletonCenters=0,wholeRows=0,longest=0;
for(let mode=0;mode<20;mode++){
  let row=0n;
  for(let x=-24;x<=130;x++){
    let v=mode===0 ? x===0 : x<0 ? ((x*x+17*mode+3*x)%23)<6 : ((x*x+11*x+mode*7)%(7+mode))<3+mode%5;
    if(v)row|=1n<<BigInt(origin+x);
  }
  const rows=[row];for(let t=1;t<=steps;t++)rows.push(update(rows[t-1]));
  for(let T=0;T<48;T++)for(let c=-16;c<=18;c++){
    if(!at(rows[T],c))continue;
    const n=west(rows[T],c);let v=3n*n+2n,d=0;
    while(!(v&1n)){v>>=1n;d++;}
    assert(T+d+1<=steps);
    for(let a=0;a<=d;a++)assert.equal(at(rows[T+a],c),1);
    assert.equal(at(rows[T+d+1],c),0);
    assert.equal(n% (1n<<BigInt(d+1)),base(d));
    assert.equal(west(rows[T+d+1],c),burst(d,n>>BigInt(d+1)));
    if(mode===0&&c===0)singletonCenters++;
    samples++;wholeRows++;longest=Math.max(longest,d+1);
  }
}
console.log(JSON.stringify({samples,singletonCenters,wholeRows,longest},null,2));
