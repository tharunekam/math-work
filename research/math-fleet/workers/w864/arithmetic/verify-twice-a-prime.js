'use strict';

function factor(n) {
  const factors=[];
  for(let a=2n;a*a<=n;a+=a===2n?1n:2n) {
    if(n%a) continue;
    let v=0;
    do { n/=a; ++v; } while(n%a===0n);
    factors.push([a,v]);
  }
  if(n>1n) factors.push([n,1]);
  return factors;
}
function power(a,e,n) {
  let r=1n;
  while(e) {
    if(e%2n) r=r*a%n;
    a=a*a%n; e/=2n;
  }
  return r;
}
function integerText(_,v) { return typeof v==='bigint'?v.toString():v; }
function certificate() {
  const basis=[17n,41n,193n], all=new Set([2n]);
  if(3n**16n-1n!==2n**6n*5n*basis.reduce((p,q)=>p*q,1n)) throw Error('low-order product');
  for(const q of [2n,5n,...basis]) if(factor(q)[0][0]!==q) throw Error('factor is composite');
  const leaves=[];
  for(let mask=1;mask<8;++mask) {
    const d=basis.reduce((n,p,i)=>(mask&(1<<i))?n*p:n,1n);
    const fs=factor(d-1n);
    for(const [p] of fs) all.add(p);
    leaves.push({d,factorsOfPredecessor:fs});
  }
  const cases=[];
  for(const prime of [...all].sort((a,b)=>a<b?-1:1)) {
    const k=2n*prime,n=k**4n+1n,r=power(3n,n-1n,n);
    const primeFactors=r===1n?factor(n):[];
    if(r===1n && (primeFactors.length!==1 || primeFactors[0][0]!==n ||
                   primeFactors[0][1]!==1)) throw Error('Found a candidate: '+k);
    cases.push({prime,k,n,residue:r,primeFactors});
  }
  return {leaves,cases};
}
if(require.main===module) console.log(JSON.stringify(certificate(),integerText,2));
