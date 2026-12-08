import assert from "node:assert/strict";
import fs from "node:fs";
import {admissibleChildren} from "./admissible.mjs";

function modPow(base, exp, modulus) {
  let result = 1n;
  base %= modulus;
  while (exp > 0n) {
    if (exp % 2n) result = result * base % modulus;
    base = base * base % modulus;
    exp /= 2n;
  }
  return result;
}

function lucasTrace(index, parameter, modulus) {
  let u = 2n, v = parameter % modulus;
  for (const bit of index.toString(2)) {
    const middle = (u * v - parameter + modulus) % modulus;
    if (bit === "0") {
      u = (u * u - 2n + modulus) % modulus;
      v = middle;
    } else {
      u = middle;
      v = (v * v - 2n + modulus) % modulus;
    }
  }
  return u;
}

function jacobi(a, n) {
  if (n <= 0n || n % 2n === 0n) throw Error("Jacobi denominator must be odd and positive");
  let sign = 1;
  a = ((a % n) + n) % n;
  while (a) {
    while (a % 2n === 0n) {
      a /= 2n;
      if (n % 8n === 3n || n % 8n === 5n) sign = -sign;
    }
    if (a % 4n === 3n && n % 4n === 3n) sign = -sign;
    [a, n] = [n % a, a];
  }
  return n === 1n ? sign : 0;
}

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}

function strongSuccessors(primes) {
  const product = primes.reduce((a, p) => a * BigInt(p), 1n);
  const result = [];
  for (const p of [2657, 3761]) {
    const z = 2n ** BigInt(p), y = 2n ** BigInt((p + 1) / 2);
    const base = [z - y + 1n, (z + y + 1n) / 5n];
    const middle = z * z + z + 1n;
    const term = y * (z + 1n);
    if ((middle + term) % 13n) throw Error("Upper triple wing is not divisible by 13");
    const triple = [middle - term, (middle + term) / 13n];
    for (const [group, components, power] of [["ordinary", base, 700], ["triple", triple, 1400]]) {
      const exponent = 2n * 53n ** BigInt(power) * product;
      for (let side = 0; side < components.length; side++) {
        const c = components[side];
        let parameter = group === "ordinary" ? 11n : 3n;
        while (jacobi(parameter * parameter - 4n, c) !== -1) parameter++;
        const trace = lucasTrace(exponent, parameter, c);
        result.push({p, group, side: side ? "upper" : "lower", parameter: Number(parameter),
                     jacobi: jacobi(parameter * parameter - 4n, c), exponentBits: exponent.toString(2).length,
                     traceMod65521: Number(trace % 65521n), gcd: String(gcd(c, trace - 2n)),
                     fermatFingerprint: Number(modPow(3n,c-1n,c)%1000000007n)});
      }
    }
  }
  return result;
}

function endpointCover(primes, children) {
  const anchors = [127,211,3391,8191,13567,131071,524287,92045311];
  const endpoints = primes.filter(p => p % 42 === 31);
  let avoid13 = 0;
  for (const q of endpoints) {
    const tree = new Set([q]);
    for (const p of tree) for (const r of children.get(p)) tree.add(r);
    if (tree.has(13)) continue;
    avoid13++;
    if (!anchors.some(p => tree.has(p))) throw Error(`Uncovered endpoint ${q}`);
  }
  return {endpoints: endpoints.length, avoid13, anchors};
}

const bound = 1e12;
const {primes, children, products, primalityTests} = admissibleChildren(bound);
const result = {bound, admissible: primes.length, subsetProducts: products, primalityTests,
  endpointCover: endpointCover(primes, children), wings: strongSuccessors(primes)};
assert.deepEqual(result, JSON.parse(fs.readFileSync(new URL("./lucas.json", import.meta.url), "utf8")));
console.log(JSON.stringify(result, null, 2));
