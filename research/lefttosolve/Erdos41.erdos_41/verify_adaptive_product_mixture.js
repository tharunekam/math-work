// Exact integer audit of adaptive-cut product-mixture overlap bound.
// Run with node verify_adaptive_product_mixture.js. No minimax enumeration.
"use strict";
const assert = require("node:assert/strict");
let seed=0x8e7031a5;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
const sq=x=>x*x;
function b3(a){
 const S=new Set();
 for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
  const x=a[i]+a[j]+a[k]; if(S.has(x))return false; S.add(x);
 }return true;
}
const witness=[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074];
const rows=[witness];
for(let i=0;i<38;i++){let a=[0];for(let j=0;j<11;j++){let x=a.at(-1)+1+rnd(20);while(!b3([...a,x]))x++;a.push(x);} rows.push(a);}
const arbitrary=[];
for(let i=0;i<32;i++){let S=new Set();while(S.size<5+rnd(15))S.add(rnd(256));arbitrary.push([...S]);}
let laws=0, cells=0, groupChecks=0, thresholdChecks=0, exactBounds=0, digitChecks=0;
const total=(m)=>[...m.values()].reduce((a,b)=>a+b,0n);
function histogram(xs){const a=new Map();for(const x of xs)a.set(x,(a.get(x)||0n)+1n);return a;}
function squares(a){return [...a.values()].reduce((s,x)=>s+x*x,0n);}
const N=16n;
function randomFactor(keys,focus){
 const a=new Map(); for(let i=0;i<Number(N);i++){const x=(focus!==undefined && rnd(3))?focus:keys[rnd(keys.length)];a.set(x,(a.get(x)||0n)+1n);}assert.equal(total(a),N);return a;
}
function runs(mask,d){let z=0;for(let j=0;j<d;j++)if((mask>>j&1)&&(!j||!(mask>>(j-1)&1)))z++;return z;}
for(const [isB3,family] of [[true,rows],[false,arbitrary]])for(const a of family){
 const m=BigInt(a.length); const d=Math.max(3,Math.ceil(Math.log2(Math.max(...a)+1)));
 const M=1<<d, all=M-1;
 for(let trial=0;trial<35;trial++){
  const R=1+rnd(9), Gwant=1+rnd(Math.min(R,5)), cuts=new Set();
  while(cuts.size<Gwant){let x=1+rnd(all-1);if(trial%4===0)x=(1<<(1+rnd(d-1)))-1;cuts.add(x);if(cuts.size===d-1&&trial%4===0)break;}
  const groups=[...cuts].map(mask=>{
   const l=a.map(x=>x&mask), r=a.map(x=>x&(all^mask));
   const L=histogram(l), B=histogram(r), SL=squares(L), SR=squares(B);
   if(isB3){
    for(const [q,counts] of [[mask,L],[all^mask,B]]){
     const c=BigInt(3**(runs(q,d)+1)*M/2**q.toString(2).replace(/0/g,"").length);
     const T=squares(counts)-m;
     assert(T*T<=2n*c*m); digitChecks++;
    }
   }
   return {l,r,L,B,SL,SR,comps:[]};
  });
  for(let j=0;j<R;j++){
   const g=groups[j%groups.length], i=rnd(a.length);
   g.comps.push([randomFactor([...g.L.keys()],trial%3?g.l[i]:undefined),randomFactor([...g.B.keys()],trial%3?g.r[i]:undefined)]);
  }
  const G=BigInt(groups.length), RR=BigInt(R);
  const denom=N*N*RR*m;
  let num=0n, maxProd=0n;
  for(const g of groups){const t=g.SL*g.SR;if(t>maxProd)maxProd=t;}
  for(let i=0;i<a.length;i++){
   let q=0n;for(const g of groups)for(const [u,v] of g.comps)q+=(u.get(g.l[i])||0n)*(v.get(g.r[i])||0n);
   num+=q*m<N*N*RR?q*m:N*N*RR;cells++;
  }
  assert(num<=denom);
  assert(num**4n*m**3n<=64n*G*G*RR*maxProd*denom**4n);exactBounds++;
  if(num>0n){
   // D_g = 4 G SR/(m eta); tau_g=eta/(4D_g), eta=num/denom.
   const bad=new Set(), high=new Set();
   for(const g of groups){
    const Dn=4n*G*g.SR*denom,Dd=m*num;
    const tn=num*Dd,td=4n*denom*Dn;
    const U=new Set();
    for(const [u] of g.comps)for(const [l,w] of u)if(w*td>N*tn)U.add(l);
    assert(BigInt(U.size)*tn<=BigInt(g.comps.length)*td);
    let bg=0n,hg=0n;
    for(let i=0;i<a.length;i++){
     if(g.B.get(g.r[i])*Dd>Dn){bad.add(i);bg++;}
     if(U.has(g.l[i])){high.add(i);hg++;}
    }
    assert(bg*Dn<=g.SR*Dd);
    assert(hg*hg<=BigInt(U.size)*g.SL);
    assert(bg*denom*4n*G<=m*num);
    groupChecks+=3;
    for(const [u,v] of g.comps){
     let good=0n;
     for(let i=0;i<a.length;i++)if(g.B.get(g.r[i])*Dd<=Dn&&!U.has(g.l[i]))good+=(u.get(g.l[i])||0n)*(v.get(g.r[i])||0n);
     // Good product mass <= D_g*tau_g = eta/4.
     assert(good*4n*denom<=N*N*num);thresholdChecks++;
    }
   }
   assert(BigInt(bad.size)*denom*4n<=m*num);
   let good=0n;
   for(let i=0;i<a.length;i++)if(!bad.has(i)&&!high.has(i))for(const g of groups)for(const [u,v] of g.comps)good+=(u.get(g.l[i])||0n)*(v.get(g.r[i])||0n);
   assert(good*4n*denom<=N*N*RR*num);
  }
  laws++;
 }
}
console.log(JSON.stringify({b3rows:rows.length,arbitraryRows:arbitrary.length,laws,cells,groupChecks,thresholdChecks,exactBounds,digitChecks}));
