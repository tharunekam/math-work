"use strict";
// Node 18+. Exact finite tests for the signed packing, moment polynomials,
// repeated-site correction and cube-root transform.
function demand(ok,msg){if(!ok)throw Error(msg);}
function hist(A,h){
  const m=new Map();
  function rec(start,left,sum,vs){
    if(left===0){const b=m.get(sum)||[];b.push(vs);m.set(sum,b);return;}
    for(let i=start;i<A.length;++i)rec(i,left-1,sum+A[i],vs.concat(A[i]));
  }
  rec(0,h,0,[]);return m;
}
function factorial(n){let v=1;for(let i=2;i<=n;++i)v*=i;return v;}
function orbitSize(vs){const ctr=new Map();for(const a of vs)ctr.set(a,1+(ctr.get(a)||0));let k=factorial(vs.length);for(const c of ctr.values())k/=factorial(c);return k;}
function rowChecks(){
  let rows=0,outputs=0,signedTriples=0,orbitTests=0,laplaceIdentities=0;
  for(let mask=1;mask<4096;++mask){
    const A=Array.from({length:12},(_,i)=>i+1).filter((_,i)=>mask&(1<<i));
    if([...hist(A,3).values()].some(b=>b.length>1))continue;
    ++rows;const map=new Map();
    for(const a of A)for(const b of A)for(const c of A)if(a!==c&&b!==c){
      const t=a+b-c, n=1+(map.get(t)||0);map.set(t,n);demand(n<=2,"proper signed cap");++signedTriples;
    }
    outputs+=map.size;
    for(let h=1;h<=4;++h){
      const bins=hist(A,h);
      const counts=new Map();
      function direct(left,s){if(!left){counts.set(s,1+(counts.get(s)||0));return;}for(const a of A)direct(left-1,s+a);}
      direct(h,0);
      for(const [s,vs] of bins){
        demand(vs.reduce((tot,v)=>tot+orbitSize(v),0)===counts.get(s),"repeated-site orbit correction");
        if(h<=3)demand(vs.length===1,"exact h-sum input");++orbitTests;
      }
      for(const m of [1,2,3]){ // Evaluate the positive-variable polynomial at 2^m instead of exp(-m/X).
        const q=2n**BigInt(m),base=A.reduce((tot,a)=>tot+q**BigInt(a),0n);
        const total=[...counts].reduce((tot,[s,n])=>tot+BigInt(n)*q**BigInt(s),0n);
        demand(total===base**BigInt(h),"transform power");++laplaceIdentities;
      }
    }
  }
  return {trueRows:rows,properSignedOutputs:outputs,properOrderedTriples:signedTriples,orbitHistogramBins:orbitTests,exactTransformPowers:laplaceIdentities};
}
function boxes(){
  let products=0,indices=0;
  for(const P of [64,256,1024]){
    const xs=new Set(),ys=new Set();
    for(let i=P;i<5*P/4;++i)for(let l=3*P/2;l<7*P/4;++l){
      const k=i+l-1;
      demand(i>=P&&l>=P&&k>=P&&i+1<=3*P&&l+1<=3*P&&k+1<=3*P,"one-shell domain");
      demand(k>=i+1&&k>=l+1,"proper coordinates");
      demand(i+l-(k+1)===0&&i+1+l+1-k===3,"sharp signed range on open cells");
      xs.add(i);ys.add(l);++products;
    }
    demand(xs.size*ys.size===P**2/16,"scale multiplicity");indices+=xs.size+ys.size;
  }
  return {cellProducts:products,coordinateIndices:indices};
}
function bernstein(){
  let checks=0,terms=0;
  for(let n=1;n<=120;++n){
    const bin=[1n];for(let i=0;i<n;++i)bin.push(bin[i]*BigInt(n-i)/BigInt(i+1));
    let norm=0n;
    for(let i=0;i<=n;++i){norm+=bin[i]*(2n**BigInt(n-i));++terms;}
    demand(norm===3n**BigInt(n),"absolute coefficient budget");++checks;
  }
  return {bernsteinDegrees:checks,integerBinomialTerms:terms};
}
function run(){return {...rowChecks(),...boxes(),...bernstein()};}
console.log(JSON.stringify(run(),null,2));
