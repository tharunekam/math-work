// Test the last two coefficients of the projection obstruction at L=3q-4.
// Run with: node verify-projection-extremes.cjs
"use strict";
const {gcd, quadraticField, longestEmpty, recurrenceStep}=require("./verify-projection.cjs");

function checkPrime(p) {
  const field=quadraticField(p);
  const projectiveCosets=new Map();
  const counts={p,generators:0,determinant_certificates:0,vector_certificates:0,actual:0,
    vector_false_negatives:0,primitive_projective_cosets:0,cosets_with_determinant:0,
    least_certified_scalars_in_a_coset:0};
  const conjugate=a=>a%p + p*((p-Math.floor(a/p))%p);
  for (let u=1;u<field.order;u++) {
    if (gcd(u,field.order)!==1) continue;
    counts.generators++;
    const coset=u%(p+1);
    if (!projectiveCosets.has(coset)) projectiveCosets.set(coset,0);
    let vector=new Int32Array(p);
    vector[0]=1;
    for (let k=1;k<=2*p-4;k++) vector=recurrenceStep(field,vector,u,k);
    const a=vector[p-3], b=vector[p-2], c=vector[p-1];
    if (conjugate(a)!==c || conjugate(b)!==b) throw Error("Frobenius symmetry failed");
    const determinant=field.sub(field.multiply(a,c),field.multiply(b,b));
    if (conjugate(determinant)!==determinant) throw Error("Determinant outside base field");
    if (determinant!==0) {
      counts.determinant_certificates++;
      projectiveCosets.set(coset,projectiveCosets.get(coset)+1);
    }
    vector=recurrenceStep(field,vector,u,2*p-3);
    const certified=vector.some(coefficient=>coefficient!==0);
    const actual=longestEmpty(field,u)>=3*p-4;
    if (certified) counts.vector_certificates++;
    if (actual) counts.actual++;
    if ((determinant!==0&&!certified)||(certified&&!actual)) throw Error("Invalid certificate");
    if (!certified&&actual) counts.vector_false_negatives++;
  }
  counts.primitive_projective_cosets=projectiveCosets.size;
  const frequencies=[...projectiveCosets.values()];
  counts.cosets_with_determinant=frequencies.filter(x=>x>0).length;
  counts.least_certified_scalars_in_a_coset=Math.min(...frequencies);
  return counts;
}

function main() {
  const fields=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].map(checkPrime);
  const total=key=>fields.reduce((n,field)=>n+field[key],0);
  return {field_count:fields.length,generator_count:total("generators"),
    primitive_projective_cosets:total("primitive_projective_cosets"),
    cosets_with_determinant:total("cosets_with_determinant"),
    determinant_certificates:total("determinant_certificates"),
    vector_certificates:total("vector_certificates"),actual:total("actual"),
    vector_false_negatives:total("vector_false_negatives"),fields};
}
console.log(JSON.stringify(main(),null,2));
