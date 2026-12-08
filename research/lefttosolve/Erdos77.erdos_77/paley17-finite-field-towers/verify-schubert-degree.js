'use strict';
const check = (s, b) => { if (!b) throw new Error(s); };
const fact = n => { let r = 1n; for (let j=2; j<=n; ++j) r *= BigInt(j); return r; };
function pfaffian(indices) {
  if (!indices.length) return [[1n, []]];
  const a = indices[0], terms = [];
  for (let j=1; j<indices.length; ++j) {
    const b = indices[j], rest = indices.filter((_,i) => i!==0 && i!==j);
    const sign = j%2 ? 1n : -1n;
    for (let s=0; s<=b; ++s) {
      const entry = s===0 ? 1n : s%2 ? -2n : 2n;
      for (const [w, degrees] of pfaffian(rest)) {
        terms.push([sign * entry * w, [a+s,b-s,...degrees]]);
      }
    }
  }
  return terms;
}
function squareFreeCoefficient(k) {
  const parts = Array.from({length:k}, (_,j)=>k-j);
  if (k%2) parts.push(0);
  const m=k*(k+1)/2, terms=pfaffian(parts);
  let coefficient=0n;
  for (const [w,ds] of terms) {
    check('weight',ds.reduce((a,b)=>a+b,0)===m);
    const den=ds.reduce((a,d)=>a*fact(d),1n);
    coefficient+=w*(fact(m)/den);
  }
  return {k,m,terms:terms.length,coefficient:Number(coefficient)};
}
function curve(p,D,ds) {
  const genusTwice=9*D+ds+2, removed=160*D;
  const valid=f=>{const q=BigInt(p)**BigInt(f),z=q+1n-BigInt(removed);
    return z>0n && z*z>q*BigInt(genusTwice)**2n;};
  let f=1; while(!valid(f)) ++f;
  return {p,D,additional_parameter_term:ds,genus_twice_upper:genusTwice,removed_upper:removed,first_sufficient_exponent:f,first_sufficient_odd_exponent:f+Number(f%2===0),previous_exponent_passes:valid(f-1)};
}
const rows=Array.from({length:5},(_,j)=>squareFreeCoefficient(j+1));
check('staircase coefficients',rows.map(x=>x.coefficient).join() === '1,1,2,12,286');
const c5=rows[4].coefficient, c3=rows[2].coefficient, c2=rows[1].coefficient;
const choose83=Number(fact(8)/(fact(3)*fact(5)));
const elevenFieldDegree=c3*c2*choose83;
const ternary=curve(3,c5*(12*2-1),c5);
const eleven=curve(11,c5*12*2,0);
check('thresholds',ternary.first_sufficient_exponent===21 && eleven.first_sufficient_exponent===10);
check('isolated reflection fit',elevenFieldDegree===112);
console.log(JSON.stringify({staircases:rows,ramified_ternary_global_degree:2*c5,reflection_global_degree:elevenFieldDegree,prime_density_lower_denominator:2*elevenFieldDegree,curves:[ternary,eleven]},null,2));
