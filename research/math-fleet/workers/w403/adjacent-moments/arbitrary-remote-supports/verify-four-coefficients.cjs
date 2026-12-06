"use strict";

function elementary(mask,H) {
  const out=[1],mod=2**H-1;
  for(let i=0;i<H;i++) if(mask&(1<<i)) {
    out.push(0);
    for(let k=out.length-1;k>0;k--) out[k]=(out[k]+(out[k-1]<<i))&mod;
  }
  while(out.length<5) out.push(0);
  return out;
}

function table(H) {
  const count=2**H, mod=count-1;
  const es=Array.from({length:count},(_,j)=>elementary(j,H));
  const W=Array.from({length:8},(_,d)=>es.map(a=>{
    let value=1, rising=1;
    for(let j=1;j<a.length;j++){rising=Math.imul(rising,d+j-1)&mod;value+=Math.imul(rising,a[j]);}
    return value&mod;
  }));
  function matches(q,C,B,A,D) {
    const left=Math.imul(W[q+1][C],es[A][q]);
    const right=Math.imul((q+1)*(q+2)/2,Math.imul(W[q+3][B],es[D][q]));
    return !((left-right)&mod);
  }
  return {W,matches};
}

function binary() {
  let front=[[0,0,1,1]];
  const counts=[];
  for(let H=2;H<=9;H++) {
    const bit=2**(H-1), {matches}=table(H), next=[];
    for(const [C,B,A,D] of front) for(const b of [B,B+bit]) {
      for(const c of [C,C+bit]) if(matches(0,c,b,A,D)) {
        for(const a of [A,A+bit]) if(matches(2,c,b,a,D)) {
          for(const d of [D,D+bit]) {
            if([1,2,3,4].every(q=>matches(q,c,b,a,d))) next.push([c,b,a,d]);
          }
        }
      }
    }
    front=next;counts.push(front.length);
  }
  return counts;
}

function direct(H) {
  const {W,matches}=table(H), M=2**H, inv=new Map(), counts=[0,0,0,0];
  for(let C=0;C<M;C+=2) {
    if(inv.has(W[1][C])) throw Error("fixed-mask injection");
    inv.set(W[1][C],C);
  }
  for(let B=0;B<M;B+=2) for(let A=1;A<M;A+=2) {
    const C=inv.get(W[3][B]);
    if(C===undefined) throw Error("fixed inverse");
    const unit=3*W[4][B];
    let inverse=1;
    for(let d=1;d<H;d*=2) inverse=Math.imul(inverse,2-Math.imul(unit,inverse))&(M-1);
    const D=Math.imul(Math.imul(W[2][C],A),inverse)&(M-1);
    if(!matches(0,C,B,A,D)||!matches(1,C,B,A,D)||!(D&1)) throw Error("direct inverse");
    counts[0]++;
    for(let q=2;q<=4;q++) {if(!matches(q,C,B,A,D))break;counts[q-1]++;}
  }
  return counts;
}
function main(){return {digitFrontiers:binary(),direct:Array.from({length:8},(_,i)=>({precision:i+2,counts:direct(i+2)}))};}

console.log(JSON.stringify(main(),null,2));
