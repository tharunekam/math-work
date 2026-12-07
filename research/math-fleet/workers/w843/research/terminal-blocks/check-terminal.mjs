// Exact arithmetic checks for the three terminal-block regimes.
import assert from "node:assert/strict";
const pairs = [
  {regime:"short dyadic cutoff", t:80, c:1111, d:1591},
  {regime:"middle dyadic cutoff", t:24, c:467, d:467},
  {regime:"long dyadic cutoff", t:8, c:110, d:158},
];
for (const {t,c,d} of pairs) {
  assert(d <= 20*t);
  assert(2n**BigInt(c)*108n**BigInt(t) < 2n**BigInt(27*t));
}
assert(10*24+13*67===1111 && 10*72+13*67===1591);
assert(3*24+5*79===467 && 3*24+5*79===467);
assert(24+2*43===110 && 72+2*43===158);
assert(14+2048*3===6158 && 15+512*8<=6158);
assert(14+2048*2===4110 && 15+512*7<=4110);

const ninth = j => j < 3 ? 1n : j < 5 ? 2n : 2n+BigInt(Math.floor((j-1)/2));
const order = (mode,j) => j===0 && mode!=="full" ? 0n :
  j===2 && mode==="middle" ? 2n : ninth(j);
const prod = (xs,f) => xs.reduce((a,x)=>a*f(x),1n);
const tests=[];
for(let m=12;m<=64;m++) {
  const J=Array.from({length:m},(_,j)=>j);
  const cap=J.map(j=>1n+BigInt((m*37+j*19+j*j)%47));
  const tail=prod(J.slice(2),j=>cap[j]**(2n*ninth(j)));
  for(const mode of ["full","middle","high"]) {
    const direct=prod(J,j=>cap[j]**(2n*order(mode,j)));
    const factor=cap[0]**(2n*order(mode,0))*cap[1]**2n*(mode==="middle"?cap[2]**2n:1n)*tail;
    assert.equal(direct,factor);
  }
  const tailExponent=J.slice(2).reduce((v,j)=>v+(2n*ninth(j))*(2n**BigInt(m-j)),0n);
  assert(24n*tailExponent<=43n*(2n**BigInt(m)));
  tests.push(m);
}
const norm=(n,d)=>({n,d}), add=(a,b)=>norm(a.n*b.d+b.n*a.d,a.d*b.d);
const less=(a,b)=>a.n*b.d<=b.n*a.d;
const A=norm(49n**3n*200n,50n**3n*6n*99n), B=norm(49n**5n,50n**5n*40n);
assert(less(add(norm(61n,100n),B),add(A,A)));
assert(less(norm(3n,10n),A));
assert(13n*263n**16n>20n*256n**16n);
assert(7n*25n*100n*2048n+2n*100n*16n*18n<61n*16n*18n*2048n);
const report={regimes:pairs, product_cases:tests.length*3, tail_cases:tests.length,
  improved_pair_budgets:2, endpoints:"equality in the small and middle regimes",kernel_status:"pending"};
console.log(JSON.stringify(report,null,2));
