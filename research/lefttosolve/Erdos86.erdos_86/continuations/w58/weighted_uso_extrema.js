"use strict";
function must(ok, where) { if (!ok) throw Error(where); }
function pop(x) {let c=0; for (;x;x&=x-1) ++c; return c;}
function brackets(y,n) {
  let F=y;
  for(let i=0;i<n;++i) {
    let h=0;
    for(let step=1;step<n;++step) {
      h+= ((y>>>((i+step)%n))&1) ? 1 : -1;
      if(h<=0) {if(!h) F^=1<<i; break;}
    }
  }
  return F;
}
// States are twice their analytic values. Integer weights give integral states.
function folded(weights,y) {
  const n=weights.length,mask=(1<<n)-1,drift=weights.reduce(
    (s,a,i)=>s+(((y>>>i)&1) ? -a : a),0);
  must(drift!==0,"nongeneric weights");
  if(drift>0) return y^((y>>>1)|((y&1)<<(n-1)));
  function lap(start, word) {
    let z=start,F=0;
    for(let i=n-1;i>=0;--i) {
      const one=Boolean(y & (1<<i));
      if(word) {
        must(z!==0,"fixed orbit hits a fold crossing");
        if(one!==(z<0)) F|=1<<i;
      }
      z=2*weights[i]+(one ? -Math.abs(z) : Math.abs(z));
    }
    return word ? F&mask : z;
  }
  const radius=4*(weights.reduce((s,a)=>s+Math.abs(a),0)+1);
  let lo=-radius,hi=radius;
  must(lap(lo,false)>lo && lap(hi,false)<hi,"fixed point bracket");
  while(lo<hi) {
    const mid=Math.floor((lo+hi)/2);
    if(lap(mid,false)>mid) lo=mid+1; else hi=mid;
  }
  must(lap(lo,false)===lo,"integral doubled fixed point");
  return lap(lo,true);
}
function directRow(weights, x) {
  const n=weights.length;
  let row=0;
  for(let i=0;i<n;++i) {
    let score=weights[i], phase=1;
    for(let d=1;d<n;++d) {
      const j=(i+n-d)%n;
      if(x&(1<<j)) phase=-phase;
      score+=phase*weights[j];
    }
    must(score!==0,"generic cyclic score");
    if(score>0) row|=1<<i;
  }
  return row;
}
function run(original,checkBrackets) {
  const n=original.length,N=1<<n;
  const generic=original.every(Number.isInteger) && Array.from({length:N},(_,y)=>
    original.reduce((s,a,i)=>s+((y&(1<<i)) ? a : -a),0)).every(Boolean);
  // A 2^n perturbation preserves all strict integer sign comparisons.
  const weights=generic ? original : original.map((a,i)=>2**n*a+(1<<i));
  const F=new Uint16Array(N),O=new Uint16Array(N),seen=new Uint8Array(N);
  let sumAbs=0, pairChecks=0;
  for(let y=0;y<N;++y) {
    F[y]=folded(weights,y);
    if(checkBrackets) must(F[y]===brackets(y,n),"independent cyclic parenthesis map");
    must(!seen[F[y]],"global permutation"); seen[F[y]]=1;
    const score=original.reduce((s,a,i)=>s+((y&(1<<i))?a:-a),0);
    if(score) must((pop(F[y])%2)===Number(score>0),"threshold parity");
    sumAbs+=Math.abs(score);
    O[F[y]^1]=y;
  }
  for(let x=0;x<N;++x) for(let z=0;z<x;++z) {
    must(((x^z)&(F[x]^F[z]))!==0,"forward pair condition");
    must(((x^z)&(O[x]^O[z]))!==0,"inverse pair condition");
    ++pairChecks;
  }
  let signedSum=0,retained=0,minDegree=n;
  const rawRows=Array(n).fill(0), rows=new Uint16Array(N);
  for(let x=0;x<N;++x) {
    const row=O[x]^((pop(x)%2) ? N-1 : 0);
    must(row===directRow(weights,x^1),"explicit cyclic edge rule"); rows[x]=row;
    minDegree=Math.min(minDegree,pop(row));retained+=pop(row);
    for(let i=0;i<n;++i) {
      const sign=(row&(1<<i))?1:-1;
      rawRows[i]+=sign; signedSum+=sign*original[i];
    }
  }
  let oneEdgeSquares=0,threeEdgeSquares=0;
  for(let i=0;i<n;++i) for(let j=0;j<i;++j) {
    const a=1<<i,b=1<<j;
    for(let x=0;x<N;++x) if(!(x&(a|b))) {
      const sides=Number(Boolean(rows[x]&a))+Number(Boolean(rows[x^b]&a))+
                  Number(Boolean(rows[x]&b))+Number(Boolean(rows[x^a]&b));
      must(sides===1||sides===3,"fully frustrated squares");
      if(sides===1) ++oneEdgeSquares; else ++threeEdgeSquares;
    }
  }
  must(signedSum===sumAbs,"sharp objective");
  return {weights:original,phasePerturbed:!generic,vertices:N,pairChecks,
          retainedEdges:retained/2,minDegree,oneEdgeSquares,threeEdgeSquares,signedSum,uniformSignAbsoluteSum:sumAbs,rawRows};
}
const homogeneous=Array.from({length:11},(_,j)=>run(Array(j+1).fill(1),j%2===0));
const mixed=[[2,-3,7,1,0],[0,0,0,0],[1,1,2,3,5,8,13],
             [2,-3,5,-7,11,-13,17,-19,23],[2,2,2,-2,-2,-2,-2,2],
             [0,0,1],[-2],[1,13,-7,4,0,3,4,6,-5,8]].map(a=>run(a,false));
console.log(JSON.stringify({homogeneous,mixed},null,2));
