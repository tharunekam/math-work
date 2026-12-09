import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

const official = readFileSync(process.argv[2], "utf8");
const stock = [...official.slice(official.indexOf("def families :"), official.indexOf("def validFamily")).matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m => m.slice(1).map(BigInt));
const masks = [...official.match(/def masks : List [^\n]* := \[([^\n]+)\]/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m => m.slice(1).map(BigInt));
assert.equal(stock.length, 859);
assert.equal(masks.length, 25);

function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
function powMod(base, exponent, modulus) {
  let out=1n;
  while (exponent) {
    if (exponent%2n) out=out*base%modulus;
    exponent/=2n;
    base=base*base%modulus;
  }
  return out;
}
function factorSmall(n) {
  const factors=[];
  for (let q=2n;q*q<=n;q++) {
    if (n%q) continue;
    let exponent=0;
    while (n%q===0n) {n/=q;exponent++}
    factors.push([q,exponent]);
  }
  if (n>1n) factors.push([n,1]);
  return factors;
}

const moduli=[278460n,...masks.map(([q])=>q),...stock.map(([a,d])=>5n*a*d)];
const M=moduli.reduce((a,b)=>a/gcd(a,b)*b,1n);
const p=150n*M+1n;
const alpha=521n;
const factors=factorSmall(p-1n);
assert.equal(factors.length,163);
assert.equal(factors.reduce((acc,[q,e])=>acc*q**BigInt(e),1n),p-1n);
assert.equal(powMod(alpha,p-1n,p),1n);
for (const [q] of factors) assert.notEqual(powMod(alpha,(p-1n)/q,p),1n);
for (let k=1n;k<150n;k++) {
  const n=k*M+1n;
  assert.notEqual(powMod(2n,n-1n,n),1n);
}
assert.equal(p%278460n,1n);
for (const [q,mask] of masks) assert.equal((mask>>(p%q))&1n,1n);
for (const [a,d,f] of stock) {
  assert.equal((5n*a*a*d+1n)%f,0n);
  assert.notEqual((p+f)%(5n*a*d),0n);
}

// For w=ad the type-I candidate is f=r+j(5w), f | 5aw+1.
// Every integer here is at most 56,818,206, hence exactly represented by Number.
let first;
let trials=0;
for (let w=1;w<=3371&&!first;w++) {
  const m=5*w;
  const residue=Number((BigInt(m)-p%BigInt(m))%BigInt(m));
  for (let a=1;a<=w&&!first;a++) {
    if (w%a) continue;
    const value=5*a*w+1;
    for (let f=residue||m;f<=value;f+=m) {
      trials++;
      if (value%f===0) {first={w,m,a,d:w/a,f,e:value/f};break}
    }
  }
}
assert.deepEqual(first,{w:3371,m:16855,a:3371,d:1,f:103494,e:549});
const a=BigInt(first.a),d=BigInt(first.d),f=BigInt(first.f),e=BigInt(first.e);
const v=(p+f)/(5n*a*d);
const h=v*e-a, x=a*v*d, y=h*v*d, z=a*h*d*p;
assert.ok(0n<x && x<y && y<z);
assert.equal(5n*x*y*z,p*(x*y+x*z+y*z));
assert.ok(p<5n*x && 5n*x<=3n*p && x%v===0n && x%a===0n);
assert.equal(v+p*a,(5n*x-p)*h);
const k=(p-1n)/1260n;
assert.equal((252n*k+1n)%8171n,0n);
assert.equal(8171n%4n,3n);
assert.equal((84n*k+1n)%10733n,0n);
assert.notEqual(10733n%14n,1n);
assert.equal((p+5n)%6159n,0n);
assert.equal(6159n%5n,4n);
assert.equal((2n*p+1n)%79899n,0n);
assert.equal((79899n+1n)%10n,0n);
const rejected_tail_tests={four:8171,fourteen:10733,adaptive:6159,nested_s:2,nested_d:79899};
const certificate={rejected_tail_tests,period:M,first_prime:p,coefficient:150,primitive_root:alpha,
  factorization_of_predecessor:factors,fermat_base_for_previous_composites:2,
  previous_composites:149,masked_prime:true,stock_families_excluded:859,
  minimum_width_witness:first,trial_divisors_checked:trials,
  first_denominator:x,second_denominator:y,third_denominator:z,
  first_divisor:v,second_divisor:a,weighted_quotient:h};
console.log(JSON.stringify(certificate,(_,x)=>typeof x==="bigint"?x.toString():x,2));
