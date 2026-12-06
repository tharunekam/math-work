'use strict';

// Finite exact consistency checks for the all-h proof. The proof itself is symbolic.
const {createHash} = require('node:crypto');
const p = 10007;
const mod = x => ((x % p) + p) % p;
function power(a,n) {
  let y=1;
  while(n) {
    if(n%2) y=y*a%p;
    a=a*a%p;
    n=Math.floor(n/2);
  }
  return y;
}
const inv=x=>power(mod(x),p-2);
function assert(ok,msg) { if(!ok) throw new Error(msg); }
function ring(m) {
  const zero=()=>Array(m+1).fill(0);
  const constant=x=>{const y=zero();y[0]=mod(x);return y;};
  const add=(x,y)=>x.map((v,j)=>mod(v+y[j]));
  const scale=(x,k)=>x.map(v=>mod(v*k));
  const shift=(x,d)=>Array.from({length:m+1},(_,j)=>j<d?0:x[j-d]);
  function mul(x,y) {
    const z=zero();
    for(let i=0;i<=m;i++) if(x[i]) {
      for(let j=0;j+i<=m;j++) if(y[j]) z[i+j]=mod(z[i+j]+x[i]*y[j]);
    }
    return z;
  }
  function reciprocal(x) {
    assert(x[0]!==0,'division by nonunit');
    const z=zero();z[0]=inv(x[0]);
    for(let i=1;i<=m;i++) {
      let v=0;
      for(let j=1;j<=i;j++) v+=x[j]*z[i-j];
      z[i]=mod(-v)*z[0]%p;
    }
    return z;
  }
  function sqrt(x,lead) {
    assert(lead && mod(lead*lead)===x[0],'incorrect square-root branch');
    const y=zero();y[0]=lead;
    const d=inv(2*lead);
    for(let i=1;i<=m;i++) {
      let v=x[i];
      for(let j=1;j<i;j++) v-=y[j]*y[i-j];
      y[i]=mod(v)*d%p;
    }
    return y;
  }
  const div=(x,y)=>mul(x,reciprocal(y));
  const sq=x=>mul(x,x);
  return {add,scale,constant,shift,mul,div,sq,sqrt,zero};
}
const heights=[3,5,7,9,11,13,17,25,35,51], cases=[];
for(const h of heights) {
  const n=h-2,H=h*h,B=(H-1)/2,g=h*(H-1), r=ring(2*n+1);
  const {add,scale,constant,shift,mul,div,sq,sqrt}=r, one=constant(1), q=shift(one,1);
  const plus=add(one,q), minus=add(one,scale(q,-1)), den=sq(mul(minus,plus));
  const M=div(sq(add(constant(B-h),scale(q,-(B+h)))),den);
  const conjugate=div(sq(add(constant(B+h),scale(q,-(B-h)))),den);
  const sigma=scale(mul(q,add(div(constant(mod(B*B)),sq(plus)),div(constant(H),sq(minus)))),4);
  const V=add(add(M,scale(shift(sigma,n),-inv(2))),shift(conjugate,2*n+2));
  const U=add(add(M,scale(shift(sigma,h),-inv(2))),shift(conjugate,2*h+2));
  // These are q^n V, q^h U. q^(h-1) W is the positive square root below.
  const W=sqrt(add(mul(U,V),shift(constant(mod(g)*mod(g)),2*h-2)),M[0]);
  const R=scale(div(W,sq(minus)),4);

  function approximation(a,b) {
    const line=add(constant(a),scale(q,b)), cube=mul(sq(line),line);
    const F=div(M,sq(line));
    const term=scale(div(add(constant(a),scale(shift(one,3),b)),cube),inv(6));
    const G=scale(mul(sigma,add(term,constant(inv(3)))),-1);
    return add(F,shift(G,n));
  }
  const Vtest=approximation(1,0), Rtest=approximation(inv(2),-inv(2));
  assert(Vtest.toString()===V.toString(),'adjacent section expansion h='+h);
  assert(Rtest.toString()===R.toString(),'regular half expansion h='+h);
  for(const poly of [V,R]) {
    for(let j=1;j<=n;j++) assert(poly[n+j]===poly[n-j],'known reflected coefficient');
  }
  const tests=[];
  if(n>=9) {
    const atoms=[-3,-2,-1,-inv(2),inv(2),1,2,3];
    for(const a of atoms) for(const b of atoms) {
      const series=approximation(a,b);
      const defects=Array.from({length:n},(_,j)=>mod(series[n+j+1]-series[n-j-1]));
      const passed=defects.every(x=>x===0);
      if(passed) {
        assert(mod(a-b)===0 || mod(a+b)===0,'unexpected slope');
        assert(mod(4*a*a)===1,'unexpected half');
      }
      tests.push([mod(a),mod(b),defects.findIndex(x=>x!==0)+1]);
    }
  }
  cases.push({h,validCoefficientsEach:2*n+2,wordChecks:tests.length,
    reflectionSamplesSHA256:createHash('sha256').update(JSON.stringify(tests)).digest('hex')});
}
console.log(JSON.stringify({prime:p,heights:cases,
  exactSampledWords:cases.reduce((s,r)=>s+r.wordChecks,0),
  knownCoefficientComparisons:cases.reduce((s,r)=>s+2*r.validCoefficientsEach,0)},null,2));
