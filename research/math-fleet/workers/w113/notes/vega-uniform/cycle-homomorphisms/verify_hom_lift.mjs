import assert from 'node:assert/strict';

const adj = (i,j) => (i+1)%5===j || (j+1)%5===i;
const mass = xs => xs.reduce((x,y)=>x+y,0);
const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;

function energy(x, edge) {
  let e=0;
  for(let a=0;a<x.length;a++)for(let b=0;b<a;b++)if(edge(a,b))e+=x[a]*x[b];
  assert(Number.isSafeInteger(e));
  return e;
}

function balanced() {
  const rows=[];
  for(let trial=0;trial<11;trial++){
    const w=Array.from({length:10},(_,i)=>{const first=(trial+3*Math.floor(i/2))%11;return i%2?10-first:first;});
    for(let i=0;i<5;i++)for(let j=0;j<5;j++){
      if(!adj(i,j))continue;
      const caps=Array.from({length:5},(_,k)=>k===i?2:k===j?1:!adj(k,i)&&!adj(k,j)?2:0);
      assert.equal(mass(caps),5);
      assert.equal(energy(caps,adj),2);
      const cls=a=>Math.floor(a/2);
      const x=w.map((v,a)=>caps[cls(a)]*v);
      assert.equal(mass(x),50);
      assert.equal(energy(x,(a,b)=>adj(cls(a),cls(b))),200);
      for(let v=i*2;v<i*2+2;v++)for(let q=j*2;q<j*2+2;q++){
        for(const extras of [false,true]){
          const missing=(a,b)=>a===v&&b===q||a===q&&b===v;
          const edge=(a,b)=>{
            if(!adj(cls(a),cls(b)))return (w[a]===0||w[b]===0)&&(a+b)%2===0;
            return !missing(a,b)&&(!extras||(a+b+trial)%7!==0);
          };
          const actual=energy(x,edge);
          const bound=200-2*w[v]*w[q];
          if(extras)assert(actual<=bound);else assert.equal(actual,bound);
          if(w[v]*w[q])assert(actual<200);
          rows.push([actual,bound,w[v]*w[q]===0,extras]);
        }
      }
    }
  }
  return {cases:rows.length,singleMissingExact:rows.filter(r=>!r[3]).length,
    positiveProduct:rows.filter(r=>!r[2]).length,zeroProduct:rows.filter(r=>r[2]).length,
    additionalDeletionsImprove:rows.filter(r=>r[0]<r[1]).length};
}

function arbitrary() {
  let cases=0, zeroClass=0, strict=0;
  for(let t=0;t<48;t++){
    const cls=a=>Math.floor(a/2);
    const w=Array.from({length:10},(_,a)=>cls(a)===t%6?0:(a+t*3+cls(a))%8);
    const W=Array.from({length:5},(_,i)=>w[2*i]+w[2*i+1]);
    for(let step=0;step<10;step++){
      const y=W.map((c,i)=>(i*3+step*2+t)%(c+1));
      const d=W.reduce((l,c)=>c?lcm(l,c):l,1);
      const x=w.map((v,a)=>W[cls(a)]?v*y[cls(a)]*(d/W[cls(a)]):0);
      assert(x.every((v,a)=>Number.isSafeInteger(v)&&0<=v&&v<=w[a]*d));
      for(let i=0;i<5;i++)assert.equal(x[2*i]+x[2*i+1],d*y[i]);
      assert.equal(mass(x),d*mass(y));
      const target=(i,j)=>i!==j&&(adj(i,j)||(i+j+t)%3===0);
      const source=(a,b)=>target(cls(a),cls(b)) ? (a+b+t)%6!==0 : (w[a]===0||w[b]===0);
      const original=energy(x,source),quotient=energy(y,target)*d*d;
      assert(original<=quotient);
      if(original<quotient)strict++;
      if(W.includes(0))zeroClass++;
      cases++;
    }
  }
  return {cases,atLeastOneZeroClass:zeroClass,strictImprovement:strict};
}

console.log(JSON.stringify({balanced:balanced(),arbitrary:arbitrary()},null,2));
