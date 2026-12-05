// Verify field-valued phase-direction sums and the bound from distinct circular gaps.
// Run with: node verify-phase-support.cjs
"use strict";
const {gcd,quadraticField,recurrenceStep,longestEmpty}=require("./verify-projection.cjs");

function phaseSums(field,u,length) {
  const {p,order,powers}=field;
  const unitProduct=new Int32Array(order);
  const inv=new Int32Array(p);
  for (let i=1;i<p;i++) {
    for (let j=1;j<p;j++) {
      if (i*j%p===1) { inv[i]=j; break; }
    }
  }
  for (let i=0;i<order;i++) unitProduct[i]=(1-2*(powers[u*i%order]%p)+2*p)%p;
  let zeroes=0, product=1;
  function extend(a) {
    if (a===0) zeroes++; else product=product*a%p;
  }
  function drop(a) {
    if (a===0) zeroes--; else product=product*inv[a]%p;
  }
  for (let i=0;i<length;i++) extend(unitProduct[i]);
  const sums=new Int32Array(p+1);
  let phases=0;
  for (let i=0;i<order;i++) {
    if (zeroes===0) {
      phases++;
      sums[i%(p+1)]=(sums[i%(p+1)]+product)%p;
    }
    drop(unitProduct[i]);
    extend(unitProduct[(i+length)%order]);
  }
  return {sums,phases};
}

function checkPrime(p) {
  const f=quadraticField(p), L=2*(p-1);
  const row={p,generators:0,least_support:p+1,most_support:0,
    least_good_phases:f.order,least_certified_length:f.order,least_actual_longest:f.order,
    full_support_generators:0};
  for (let u=1;u<f.order;u++) {
    if (gcd(u,f.order)!==1) continue;
    row.generators++;
    let v=new Int32Array(p); v[0]=1;
    for (let k=1;k<=p-1;k++) v=recurrenceStep(f,v,u,k);
    const {sums,phases}=phaseSums(f,u,L);
    let support=0;
    for (let t=0;t<=p;t++) {
      let value=1;
      const e=(u*t*(p-1))%f.order;
      for (let j=0;j<p;j++) {
        const exponent=(f.order-((e*(j+1))%f.order))%f.order;
        value=f.add(value,f.multiply(v[j],f.powers[exponent]));
      }
      if (value!==((p-sums[t])%p)) throw Error("Direction polynomial does not equal negative phase sum");
      if (value!==0) support++;
    }
    let n=0;
    while (n*(n+1)/2<support) n++;
    const certified=L-1+n, actual=longestEmpty(f,u);
    if (support>phases || certified>actual || support===0) throw Error("Invalid phase bound");
    row.least_support=Math.min(row.least_support,support);
    row.most_support=Math.max(row.most_support,support);
    row.least_good_phases=Math.min(row.least_good_phases,phases);
    row.least_certified_length=Math.min(row.least_certified_length,certified);
    row.least_actual_longest=Math.min(row.least_actual_longest,actual);
    if (support===p+1) row.full_support_generators++;
  }
  return row;
}

function main() {
  const fields=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].map(checkPrime);
  return {field_count:fields.length,generator_count:fields.reduce((n,f)=>n+f.generators,0),fields};
}
console.log(JSON.stringify(main(),null,2));
