'use strict';
const {representation, decide, verify, calibration} = require('./digit-flatness.js');
const check = (ok, msg) => { if (!ok) throw Error(msg); };
function signAt(row, base, n) {
  let q = row.start, sign = 1;
  while (n > 0) {
    const [next, w] = row.digits[q][n % base];
    sign *= w; q = next; n = Math.floor(n / base);
  }
  return BigInt(sign * row.terminal[q]);
}
function direct(base, rows, max) {
  let a = Array(max + 1).fill(0n); a[0] = 1n;
  rows.forEach((row, k) => {
    const b = Array(max+1).fill(0n);
    for (let i=0; i<=max; ++i)
      for (let j=0; i+(k+1)*j<=max; ++j) b[i+(k+1)*j] += a[i]*signAt(row,base,j);
    a=b;
  });
  return a;
}
const results=calibration();
const four=results[0], nine=results[1];
const a=direct(2,four.rows,575);
for(let n=0;n<a.length;++n) {
  let id=0;
  for(const d of n.toString(2)) id=four.certificate.states[id].next[Number(d)];
  check(BigInt(four.certificate.states[id].coeff)===a[n],'four-factor direct');
  check(a[n]===a[n%24],'period-24 formula');
}
check(direct(2,nine.rows,2)[2]===2n,'nine-factor negative witness');
const ternaryRows=[
  {start:0,terminal:[1,-1],digits:[[[0,1],[1,-1],[0,-1]],[[1,1],[0,1],[1,-1]]]},
  {start:0,terminal:[1],digits:[[[0,1],[0,-1],[0,-1]]]}
];
const ternary=direct(3,ternaryRows,121), model=representation(3,ternaryRows);
for(let n=0;n<ternary.length;++n) {
  let v=model.initial;
  for(const d of n.toString(3)) {
    v=model.mat[Number(d)].map(row=>row.reduce((s,x,i)=>s+x*v[i],0n));
  }
  check(v[0]===ternary[n],'ternary direct');
}
const t=decide(3,ternaryRows);check(verify(3,ternaryRows,t),'ternary verification');
const copy=x=>JSON.parse(JSON.stringify(x));
const broken=[copy(four.certificate),copy(four.certificate),copy(four.certificate)];
broken[0].states[0].coeff=-1;
broken[1].states[0].next[1]=0;
broken[2].nullRows[0][0]='1';
for(const c of broken) check(!verify(2,four.rows,c),'bad certificate accepted');
console.log(JSON.stringify({cases:results,
  direct_four_degrees:576, four_period:24, direct_nine_witness:2, ternary_degrees:122,
  mutation_rejections:3},null,2));