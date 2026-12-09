"use strict";

function enumerateExtreme(plan, firstStart = 0, firstStop = Infinity) {
  const {n, parity, k, upper, maxP} = plan;
  const top = BigInt(upper) + 1n;
  const primes = [];
  for (let p = 2; p <= Math.max(40000, maxP); p++) {
    if (primes.every(q => q*q > p || p % q !== 0)) primes.push(p);
  }
  const selected = primes.filter(p => p <= maxP && (!parity || p !== 2));
  const prefix = [1n];
  for (const p of selected) prefix.push(prefix.at(-1) * BigInt(p));
  const goal = n-k;
  const trial = primes.filter(p => p <= 40000).map(p => {
    const value = BigInt(p), powers = [1n];
    for (let i = 1; i <= goal; i++) powers.push(powers.at(-1) * value);
    return {p, value, square: value*value, powers};
  });
  const near = [], unresolved = [];
  let supports = 0, sides = 0, pairs = 0;
  function examine(x,y,m) {
    pairs++;
    let rest = y;
    const known = [];
    for (const {p,value,square,powers} of trial) {
      if (rest % value === 0n) {
        known.push(p);
        while (rest % value === 0n) rest /= value;
      }
      const missing = goal-known.length;
      if (missing <= 0) { near.push({x:String(x), y:String(y), m:String(m), known, rest:String(rest)}); return; }
      if (rest < powers[missing]) return;
      if (square > rest) {
        if (rest > 1n) known.push(String(rest));
        if (known.length >= goal) near.push({x:String(x), y:String(y), m:String(m), known, rest:"1"});
        return;
      }
    }
    unresolved.push({x:String(x), y:String(y), m:String(m), known, rest:String(rest)});
  }
  function visit(i, left, product, depth) {
    if (left === 0) {
      supports++;
      for (let x = product; x <= top; x += product) {
        if (Number(x % 2n) !== parity) continue;
        sides++;
        if (x > 1n) examine(x, x-1n, x-1n);
        if (x < top) examine(x, x+1n, x);
      }
      return;
    }
    const start = depth === 0 ? Math.max(i,firstStart) : i;
    const stop = depth === 0 ? Math.min(selected.length,firstStop) : selected.length;
    for (let j = start; j < stop && j+left <= selected.length; j++) {
      if (product*prefix[j+left] > top*prefix[j]) break;
      visit(j+1, left-1, product*BigInt(selected[j]), depth+1);
    }
  }
  // k is the largest arithmetic possibility for this parity. A side therefore
  // has exactly one k-prime support and is visited once.
  visit(0, k, 1n, 0);
  return {n, k, parity, upper, maxP, firstStart, firstStop:Number.isFinite(firstStop)?firstStop:null,
    supports, sides, pairs, near, unresolved};
}

if (require.main === module) {
  const fs = require("node:fs");
  const plans = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  for (const plan of plans) console.log(JSON.stringify(enumerateExtreme(plan)));
}
module.exports = {enumerateExtreme};
