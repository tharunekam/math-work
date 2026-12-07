"use strict";

const fs = require("node:fs");

function histogramProjection(support, mode, prime) {
  const D = support.reduce((a, b) => a * b, 1);
  if (2 * D > 65535 || 2 * (prime - 1) ** 2 > Number.MAX_SAFE_INTEGER) throw Error("Unsupported exact range");
  function fib(n) {
    if (!n) return [0, 1];
    const [a, b] = fib(Math.floor(n / 2));
    const c = a * ((2 * b - a + prime) % prime) % prime;
    const d = (a * a + b * b) % prime;
    return n % 2 ? [d, (c + d) % prime] : [c, d];
  }
  function factors(n) {
    const ps = [];
    for (let i = 2; i * i <= n; i++) {
      if (n % i) continue;
      ps.push(i);
      while (n % i === 0) n /= i;
    }
    if (n > 1) ps.push(n);
    return ps;
  }
  const period = 2 * mode * D;
  const isPeriod = n => fib(n).join() === "0,1";
  const periodPrimeDivisors = factors(period);
  if (factors(prime)[0] !== prime || !isPeriod(period) || periodPrimeDivisors.some(q => isPeriod(period/q))) {
    throw Error("Primality or exact period check failed");
  }
  const sides = [2, 4].map(s => Array.from({length: D}, (_, k) => fib(6*k+s)[0]));
  const names = new Uint16Array(2*D*D);
  const prefix = new Uint32Array(prime+1);
  const cursor = new Uint32Array(prime);
  const phases = [];
  for (let phase=0; phase<6; phase++) {
    const squares = Array.from({length:D}, (_,t) => fib(6*t+phase)[0]**2 % prime);
    prefix.fill(0);
    for (const xs of sides) for (const x of xs) for (const y of squares) {
      prefix[(x+y)%prime+1]++;
    }
    for (let r=0; r<prime; r++) prefix[r+1] += prefix[r];
    if (prefix[prime] !== names.length) throw Error("Cell mismatch");
    cursor.set(prefix.subarray(0,prime));
    for (let side=0; side<2; side++) for (const x of sides[side]) for (let t=0; t<D; t++) {
      const r = (x+squares[t])%prime;
      names[cursor[r]++] = 2*t+side;
    }
    const results = [];
    for (let mask=1; mask<8; mask++) {
      const complement = support.reduce((z,q,i) => (mask & (1<<i)) ? z : z*q,1);
      const mark = new Int32Array(complement).fill(-1);
      const left = new Uint32Array(complement);
      const right = new Uint32Array(complement);
      let a=0, b=0, sum=0;
      for (let r=0; r<prime; r++) {
        for (let k=prefix[r]; k<prefix[r+1]; k++) {
          const id=names[k], g=(id>>1)%complement;
          if (mark[g] !== r) {
            mark[g]=r;
            left[g]=right[g]=0;
          }
          if (id&1) b=Math.max(b,++right[g]);
          else a=Math.max(a,++left[g]);
          sum=Math.max(sum,left[g]+right[g]);
        }
      }
      results.push([mask,a,b,sum]);
    }
    phases.push(results);
  }
  return {support, mode, prime, D, exact_period:period, period_prime_divisors:periodPrimeDivisors,
          phases, ordered_cells_per_phase:2*D*D};
}

for (const filename of process.argv.slice(2)) {
  const saved = JSON.parse(fs.readFileSync(filename, "utf8"));
  const rows = Array.isArray(saved) ? saved : [saved];
  for (const row of rows) {
    const actual = histogramProjection(row.support, row.mode, row.prime);
    if (JSON.stringify(actual) !== JSON.stringify(row)) throw Error("Verification failed for "+row.prime);
    process.stdout.write("Verified " + row.prime + "\n");
  }
}
