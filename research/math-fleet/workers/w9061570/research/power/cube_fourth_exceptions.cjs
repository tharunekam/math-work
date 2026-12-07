"use strict";

function evaluate(factors,k) {
  let m=1n,code="";
  for(const [p,e] of factors) {
    m*=BigInt(p)**BigInt(e);
    code+=String(p)+String(k*e);
  }
  const value=BigInt(code), original=m**BigInt(k);
  return {base:Number(m),encoded:String(value),input:String(original),
    nondecrease:value>=original,fixed:value===original};
}

function finiteCubeCandidates() {
  const exceptions=[],fixed=[];
  let seen=0;
  for(let e2=0;e2<=2;e2++) for(let e3=0;e3<=1;e3++) for(let mask=0;mask<64;mask++) {
    const factors=[];
    if(e2) factors.push([2,e2]);
    if(e3) factors.push([3,e3]);
    [5,7,11,13,17,19].forEach((p,i)=>{if((mask>>i)&1)factors.push([p,1]);});
    if(!factors.length)continue;
    const x=evaluate(factors,3);
    if(x.nondecrease)exceptions.push(x);
    if(x.fixed)fixed.push(x);
    seen++;
  }
  exceptions.sort((a,b)=>a.base-b.base);
  return {candidates:seen,exceptions,fixed};
}

function directCrosscheck(bound) {
  const factor=Uint32Array.from({length:bound+1},(_,i)=>i),cube=[],fourth=[];
  for(let p=2;p*p<=bound;p++)if(factor[p]===p)for(let n=p*p;n<=bound;n+=p)
    if(factor[n]===n)factor[n]=p;
  for(let m=2;m<=bound;m++){
    const factors=[];
    for(let n=m;n>1;){
      const p=factor[n]; let e=0;
      while(n%p===0){n/=p;e++;}
      factors.push([p,e]);
    }
    if(evaluate(factors,3).nondecrease)cube.push(m);
    if(evaluate(factors,4).nondecrease)fourth.push(m);
  }
  return {bound,cube,fourth};
}

const final = finiteCubeCandidates();
const cross = directCrosscheck(200000);
if(final.candidates!==383||final.fixed.length||final.exceptions.length!==33||
   JSON.stringify(cross.cube)!==JSON.stringify(final.exceptions.map(x=>x.base))||
   JSON.stringify(cross.fourth)!=="[2,6]") throw Error("Finite check failed");
console.log(JSON.stringify({finite_cube:final,direct:cross},null,2));
