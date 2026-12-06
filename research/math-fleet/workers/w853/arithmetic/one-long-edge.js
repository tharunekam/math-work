"use strict";
function assert(test) { if(!test) throw Error("one-long-sector check failed"); }
function steps(a,b,mode) {
  return Array.from({length:16},(_,mask)=>{
    const edges=[];
    const blocked=mask|(mode==="block"?16:0);
    if(mode==="skip") {
      if(blocked&1) edges.push([blocked>>1,1n]);
      return edges;
    }
    for(const [j,w] of [[0,b],[1,a],[3,a],[4,b]]) {
      const bit=1<<j, next=blocked|bit;
      if(!(blocked&bit)&&(next&1)) edges.push([next>>1,w]);
    }
    return edges;
  });
}
function oneLong(a,b,nmax) {
  const normal=steps(a,b,"normal"),skip=steps(a,b,"skip"),block=steps(a,b,"block");
  const blank=()=>Array(16).fill(0n);
  function add(target,source,matrix,k=1n) {
    for(let mask=0;mask<16;++mask) if(source[mask]) {
      for(const [dest,w] of matrix[mask]) target[dest]+=k*w*source[mask];
    }
  }
  let before=blank(),waiting=blank(),distance=blank(),done=blank();
  before[3]=1n;
  const values=[0n];
  for(let i=0;i<nmax;++i) {
    let post=blank(),nextWaiting=blank(),nextDistance=blank(),nextDone=blank();
    add(post,before,normal);
    add(nextWaiting,before,skip); add(nextDistance,before,skip,3n);
    add(nextWaiting,waiting,normal);
    add(nextDistance,distance,normal); add(nextDistance,waiting,normal);
    add(nextDone,done,normal); add(nextDone,distance,block);
    before=post; waiting=nextWaiting; distance=nextDistance; done=nextDone;
    values.push(2n*done[3]);
  }
  return values;
}
function direct(n,a,b) {
  const count=new Uint8Array(2**n),none=Array(2**n).fill(0n),one=none.slice(); none[0]=1n;
  for(let m=1;m<none.length;++m) {
    const i=(count[m]=1+count[m&(m-1)])-1;
    for(let bits=m;bits;bits&=bits-1) {
      const bit=bits&-bits,j=31-Math.clz32(bit),d=Math.abs(i-j),q=m^bit;
      if(d>=3) one[m]+=BigInt(d)*none[q];
      if(d===1||d===2) {
        const w=d===1?a:b;
        none[m]+=w*none[q]; one[m]+=w*one[q];
      }
    }
  }
  return one.at(-1);
}
const nmax=4000,swapped=oneLong(2n,1n,nmax),natural=oneLong(1n,2n,nmax);
for(let n=0;n<=13;++n) {
  assert(swapped[n]===direct(n,2n,1n)); assert(natural[n]===direct(n,1n,2n));
}
const ties=[],losses=[];
for(let n=0;n<=nmax;++n) {
  if(swapped[n]===natural[n])ties.push(n);
  if(swapped[n]<natural[n])losses.push(n);
}
assert(ties.join(",")==="0,1,2,3,5" && losses.length===0);
console.log(JSON.stringify({exhaustiveThrough:nmax,independentThrough:13,ties,losses,
   initial:Array.from({length:10},(_,n)=>[n,String(natural[n]),String(swapped[n])])},null,2));
