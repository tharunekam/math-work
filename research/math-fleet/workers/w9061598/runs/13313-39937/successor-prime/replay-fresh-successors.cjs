"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const receipt = JSON.parse(fs.readFileSync(path.join(__dirname, "fresh-successor-certificate.json"), "utf8"));

function gcd(a,b) {
  while (b !== 0n) [a,b] = [b,a%b];
  return a < 0n ? -a : a;
}

function jacobi(a,n) {
  assert(n > 0n && n%2n === 1n);
  let sign = 1;
  a = (a%n+n)%n;
  while (a !== 0n) {
    while (a%2n === 0n) {
      a /= 2n;
      if (n%8n === 3n || n%8n === 5n) sign = -sign;
    }
    [a,n] = [n,a];
    if (a%4n === 3n && n%4n === 3n) sign = -sign;
    a %= n;
  }
  return n === 1n ? sign : 0;
}

function lucasTrace(t, exponent, modulus) {
  let u = 2n, v = t%modulus;
  for (const bit of exponent.toString(2)) {
    const next = (u*v-t)%modulus;
    if (bit === "0") {
      u = (u*u-2n)%modulus;
      v = next;
    } else {
      u = next;
      v = (v*v-2n)%modulus;
    }
  }
  return (u+modulus)%modulus;
}

function quadraticTrace(t, exponent, modulus) {
  let a = 0n, b = 1n;
  for (const bit of exponent.toString(2)) {
    const aa = a*a%modulus, ab = a*b%modulus, bb = b*b%modulus;
    const c = (t*aa+2n*ab)%modulus, d = (bb-aa)%modulus;
    if (bit === "1") {
      a = (t*c+d)%modulus;
      b = -c;
    } else {
      a = c;
      b = d;
    }
  }
  return ((t*a+2n*b)%modulus+modulus)%modulus;
}

function primePowers(bound, limit) {
  const composite = new Uint8Array(bound+1);
  const powers = [];
  for (let p=2; p<=bound; p++) {
    if (composite[p]) continue;
    for (let n=p*p; n<=bound; n+=p) composite[n]=1;
    const prime=BigInt(p);
    let e=prime;
    while (e*prime<=limit) e*=prime;
    powers.push(e);
  }
  return powers;
}

const layers = [13313n,39937n].map(b => (b**64n+1n)/2n);
const R = [2n,3n,5n,7n,19n,31n,223n,607n,2n**3328n+1n,...layers].reduce((x,y) => x*y);
const baseExponent = R**1000n;
const powers = primePowers(receipt.cutoff,2n**1000n);
for (const [i,row] of receipt.rows.entries()) {
  const N=layers[i], T=BigInt(row.trace);
  assert.equal(jacobi(T*T-4n,N),row.jacobi);
  assert.equal(row.jacobi,-1);
  assert.equal(N.toString(2).length,row.modulus_bit_length);
  assert.equal(baseExponent.toString(2).length,row.core_exponent_bits);
  assert.equal(powers.length,row.extra_prime_powers);
  assert.equal(powers.reduce((a,p) => a+p.toString(2).length,0),row.extra_sum_bit_lengths);
  for (const method of [lucasTrace,quadraticTrace]) {
    let value = method(T,baseExponent,N);
    assert.equal(value.toString(),row.core_residue);
    assert.equal(gcd(value-2n,N),1n);
    for (const e of powers) value=method(value,e,N);
    assert.equal(value.toString(),row.full_residue);
    assert.equal(gcd(value-2n,N),1n);
    process.stdout.write(`${row.layer_base}: ${method.name} verified both unit gcds\n`);
  }
}
