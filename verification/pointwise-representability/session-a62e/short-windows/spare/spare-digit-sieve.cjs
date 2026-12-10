#!/usr/bin/env node
'use strict';
// Run: node spare-digit-sieve.cjs > receipt.json
// Arbitrary one forbidden class per order row. The original 2027025 core,
// its mixed budget and the order table are from sess-20261208-1450-91c7b2,
// SunPeelingCertificateA639.lean, blob 31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f.
// This independently regenerates the rows, then checks a different lift schedule.
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const hash = a => createHash('sha256').update(JSON.stringify(a)).digest('hex');
function prime(p) {
  for (let i=2; i*i<=p; i++) if (p%i===0) return false;
  return p>=2;
}
function order(p) {
  let x=1;
  for (let i=1; i<p; i++) {
    x=(x*9)%p;
    if (x===1) return i;
  }
  throw Error('missing order');
}
function gcd(a,b) {while (b) [a,b]=[b,a%b]; return a}
const rows=[];
for (let p=7; p<=9239; p+=4) if (prime(p)) rows.push([p,order(p)]);
assert.equal(rows.length,575);
assert.equal(hash(rows),'f36a72842f39d139d1b9e34d32cc31282b3f86a9a2e8fbf9d93728acf89f3e23');
const core=2027025, axes=[81,25,7,11,13], prod=a=>a.reduce((x,y)=>x*y,1);
assert.equal(prod(axes),core);
assert(axes.every((a,i)=>axes.slice(i+1).every(b=>gcd(a,b)===1)));
const basic=rows.filter(([,m])=>core%m===0);
const free=axes.map(a=>basic.reduce((t,[,m])=>a%m===0?t-a/m:t,a));
assert.deepEqual(free,[44,18,6,8,13]);
// Keep exactly free[i] values left after pure rows. A mixed row occupies
// at most min(free[i], axis[i]/gcd(axis[i],m)) choices on coordinate i.
const mixed=basic.filter(([,m])=>!axes.some(a=>a%m===0));
const charge=mixed.reduce((t,[,m])=>t+prod(axes.map((a,i)=>Math.min(free[i],a/gcd(a,m)))),0);
const credit=prod(free)-charge;
assert.equal(credit,735);
const N=1421472473796375n, L=210000000000000n, K=1024n;
const extras=new Map([[19,[1559,4219,4903,8171]],[23,[5659,1979,8419,3083]],[29,[7019,8179,3539,4583,6323]],[31,[2543,3659,5147,5519,6263,8123,9239]]]);
const paid=new Set(basic.map(([p])=>p)), lifts=[];
let D=BigInt(core), classes=BigInt(credit);
for (const q of [3,5,7,17,19,23,29,31]) {
  const Q=BigInt(q), next=D*Q;
  assert(prime(q) && N%next===0n);
  // Distinct j in [0,q) give distinct x+jD modulo b, so each row
  // checked modulo b blocks at most one digit. All later increments
  // are multiples of next, so a mismatch modulo b persists.
  const ordinary=rows.filter(([p,m])=>!paid.has(p) && next%BigInt(m)===0n);
  const spare=extras.get(q)||[];
  function block(p,b) {
    const row=rows.find(([r])=>r===p);
    assert(row && !paid.has(p) && BigInt(row[1])%b===0n);
    assert(next%b===0n && b/gcd(b,D)===Q);
    paid.add(p);
  }
  for (const [p,m] of ordinary) block(p,BigInt(m));
  for (const p of spare) {
    assert(N%BigInt(rows.find(([r])=>r===p)[1])!==0n);
    block(p,Q);
  }
  const left=q-ordinary.length-spare.length;
  assert(left>0);
  classes*=BigInt(left);
  lifts.push({q,modulus:String(next),ordinary:ordinary.map(([p])=>p),spare,left});
  D=next;
}
assert.equal(D,N);
// For each remaining row, solving x+Nt = a mod m gives no solutions or
// one class modulo m/gcd(m,N). Project it onto a prime divisor and pad
// each forbidden set to exactly k entries, retaining all multiplicities.
const counts=new Map();
for (const [p,m] of rows) if (!paid.has(p)) {
  const r=BigInt(m)/gcd(BigInt(m),N);
  assert(r>1n);
  let q=Number(r);
  while (!prime(q) || r%BigInt(q)!==0n) --q;
  counts.set(q,(counts.get(q)||0)+1);
}
const groups=[...counts].sort(([p,k],[q,h])=>{
  const a=BigInt(k)**2n*BigInt(q)**3n, b=BigInt(h)**2n*BigInt(p)**3n;
  return a===b?p-q:a>b?-1:1;
});
assert(groups.every(([q,k])=>k>0 && k<q));
assert.equal(paid.size+groups.reduce((t,[,k])=>t+k,0),rows.length);
const min=(x,y)=>x<y?x:y, max=(x,y)=>x>y?x:y;
const grid=[0n,1n];
while (grid.at(-1)<L) {
  const n=grid.at(-1);
  grid.push(min(L,n+max(1n,n/K)));
}
function bracket(x) {
  let a=0,b=grid.length-1;
  while (a+1<b) {
    const m=(a+b)>>1;
    if (grid[m]<=x) a=m; else b=m;
  }
  return a;
}
let lo=grid.slice(), hi=grid.slice();
const trace=[];
for (const [p,count] of groups) {
  const q=BigInt(p), k=BigInt(count);
  const nextLo=[], nextHi=[];
  // True extrema over padded families are monotone and 1-Lipschitz.
  // Use this interpolation for the two gaps to the neighboring samples.
  const low=(j,x)=>max(lo[j],lo[j+1]-(grid[j+1]-x));
  const high=(j,x)=>min(hi[j+1],hi[j]+(x-grid[j]));
  let j=0;
  for (let i=0; i<grid.length; i++) {
    const n=grid[i], d=n/q, r=n%q;
    while (grid[j+1]<=d) j++;
    const s=d-grid[j], t=grid[j+1]-d-1n;
    assert(s>=0n && t>=0n);
    const u=bracket(s), v=bracket(t);
    // Intervals concatenate. Their lower extrema are superadditive,
    // and their upper extrema are subadditive. Use both endpoints.
    const a=max(lo[j]+low(u,s),lo[j+1]-high(v,t+1n));
    const A=min(hi[j]+high(u,s),hi[j+1]-low(v,t+1n));
    const b=max(lo[j]+low(u,s+1n),lo[j+1]-high(v,t));
    const B=min(hi[j]+high(u,s+1n),hi[j+1]-low(v,t));
    assert(0n<=a && a<=A && A<=d && a<=b && A<=B && b<=B && B<=d+1n);
    // A q-slice has size d or d+1. Its affine map is a bijection
    // modulo each earlier prime. Of q slices, exactly r are long.
    const least=h=>h*a+max(0n,h+r-q)*(b-a);
    const most=h=>h*A+min(h,r)*(B-A);
    const l=max(lo[i]-most(k),least(q-k));
    const h=min(hi[i]-least(k),most(q-k));
    assert(0n<=l && l<=h && h<=n);
    nextLo.push(l); nextHi.push(h);
  }
  lo=nextLo; hi=nextHi;
  trace.push([p,count,String(lo.at(-1)),String(hi.at(-1))]);
}
const lower=lo.at(-1), W=N*L;
assert(lower>0n && W<10n**30n);
const receipt={
  rows:rows.length,rowsSHA256:hash(rows),
  core:{modulus:core,rows:basic.length,mixedRows:mixed.length,axes,free,
        product:prod(free),charge,credit},
  lifts,baseClassesAtLeast:String(classes),N:String(N),paidRows:paid.size,
  paddedTail:{rows:rows.length-paid.size,groups:groups.length,order:'decreasing k^2/q^3',
    groupsSHA256:hash(groups),stageBoundsAtLSHA256:hash(trace),
    K:Number(K),samples:grid.length,L:String(L),lower:String(lower),upper:String(hi.at(-1))},
  W:String(W),survivorsInEveryWindowAtLeast:String(classes*lower)
};
console.log(JSON.stringify(receipt,null,2));
