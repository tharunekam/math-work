"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const data = JSON.parse(fs.readFileSync(path.join(__dirname,"split-profiles-through-113.json"),"utf8"));

function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a<0n ? -a : a;
}

function inverse(a,n) {
  let r=n, s=(a%n+n)%n, x=0n, y=1n;
  while (s) {
    const q=r/s;
    [r,s]=[s,r-q*s];
    [x,y]=[y,x-q*y];
  }
  assert.equal(r,1n);
  return (x+n)%n;
}

function lucas(t,e,n) {
  let a=2n, b=t;
  for (const bit of e.toString(2)) {
    const mixed=(a*b-t)%n;
    if (bit==="0") { a=(a*a-2n)%n; b=mixed; }
    else { a=mixed; b=(b*b-2n)%n; }
  }
  return (a+n)%n;
}

function primes(bound) {
  const marker=new Uint8Array(bound+1), result=[];
  for (let p=2;p<=bound;p++) {
    if (marker[p]) continue;
    result.push(p);
    for (let k=p*p;k<=bound;k+=p) marker[k]=1;
  }
  return result;
}

const [A,B]=[13313n,39937n].map(b=>(b**64n+1n)/2n);
const G=(2n**3328n+1n)*A*B, K=2n*3n*5n*7n*19n*31n*223n*607n;
const stage=primes(data.excludedSmall);
assert.equal(stage.length,data.primeCount);
assert.equal(gcd(G,stage.reduce((n,q)=>n*BigInt(q),1n)),1n);
const exponent=K**BigInt(data.seedPower)*G**BigInt(data.giantPower);
assert.equal(exponent.toString(2).length,data.exponentBits);
for (const [i,N] of [A,B].entries()) {
  const checked=data.rows.filter(row=>row.layer===[13313,39937][i]);
  assert.deepEqual(checked.map(r=>r.discriminant),primes(data.cutoff).filter(p=>p>2));
  for (const row of checked) {
    const d=BigInt(row.discriminant), T=2n*(4n+d)*inverse(4n-d,N)%N;
    const V=lucas(T,exponent,N);
    assert.equal(String(T),row.modular_trace);
    assert.equal(String(V),row.lucas_residue);
    assert.equal(gcd(V-2n,N),1n);
  }
}
process.stdout.write("Verified 58 norm-one quadratic discriminant profiles\n");
