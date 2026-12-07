"use strict";

const fs = require("node:fs");
function jointFrontier(support, mode, prime) {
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
      const highestRight = [], witness = [], touched = new Uint32Array(complement);
      for (let r=0; r<prime; r++) {
        let nTouched = 0;
        for (let k=prefix[r]; k<prefix[r+1]; k++) {
          const id=names[k], g=(id>>1)%complement;
          if (mark[g] !== r) {
            mark[g]=r;
            touched[nTouched++]=g;
            left[g]=right[g]=0;
          }
          if (id&1) right[g]++;
          else left[g]++;
        }
        for (let k=0; k<nTouched; k++) {
          const g=touched[k], a=left[g], b=right[g];
          if (highestRight[a] === undefined || highestRight[a] < b) {
            highestRight[a] = b;
            witness[a] = [r,g];
          }
        }
      }
      const frontier = [];
      let bestRight = -1;
      for (let a=highestRight.length-1; a>=0; a--) {
        if (highestRight[a] === undefined || highestRight[a] <= bestRight) continue;
        bestRight=highestRight[a];
        frontier.push([a,bestRight,...witness[a]]);
      }
      results.push([mask,frontier]);
    }
    phases.push(results);
  }
  return {support, mode, prime, D, exact_period:period, period_prime_divisors:periodPrimeDivisors,
          phases, ordered_cells_per_phase:2*D*D};
}

function primeDivisors(value) {
  const divisors = [];
  for (let p = 2; p * p <= value; p++) {
    if (value % p) continue;
    divisors.push(p);
    while (value % p === 0) value /= p;
  }
  if (value > 1) divisors.push(value);
  return divisors;
}

function groupedFrontier(support, mode, prime) {
  const D = support.reduce((product, value) => product * value, 1);
  const period = 2 * mode * D;
  if (primeDivisors(prime)[0] !== prime) throw Error("Expected a prime modulus");
  if (!Number.isSafeInteger((prime - 1) ** 2)) throw Error("Squared residue exceeds exact integer arithmetic");

  const fib = new Uint32Array(6 * D + 2);
  fib[1] = 1;
  for (let i = 2; i < fib.length; i++) fib[i] = (fib[i - 1] + fib[i - 2]) % prime;
  const isPeriod = n => fib[n] === 0 && fib[n + 1] === 1;
  const factors = primeDivisors(period);
  if (!isPeriod(period) || factors.some(p => isPeriod(period / p))) throw Error("Incorrect period");

  const sides = [2, 4].map(b => Array.from({length: D}, (_, i) => fib[6 * i + b]));
  const left = new Uint32Array(prime);
  const right = new Uint32Array(prime);
  const lastGroup = new Uint32Array(prime);
  let group = 0;
  const phases = [];
  for (let phase = 0; phase < 6; phase++) {
    const squares = Array.from({length: D}, (_, i) => fib[6 * i + phase] ** 2 % prime);
    const phaseMaxima = [];
    for (let mask = 1; mask < 8; mask++) {
      const complement = support.reduce((v, p, i) => mask & (1 << i) ? v : v * p, 1);
      const maximumRight = [], touched = new Uint32Array(prime);
      for (let start = 0; start < complement; start++) {
        group++;
        let used = 0;
        for (let t = start; t < D; t += complement) {
          for (let side = 0; side < 2; side++) {
            for (const x of sides[side]) {
              let residue = x + squares[t];
              if (residue >= prime) residue -= prime;
              if (lastGroup[residue] !== group) {
                lastGroup[residue] = group;
                touched[used++] = residue;
                left[residue] = right[residue] = 0;
              }
              if (side === 0) left[residue]++;
              else right[residue]++;
            }
          }
        }
        for (let k = 0; k < used; k++) {
          const r = touched[k], a = left[r], b = right[r];
          if (maximumRight[a] === undefined || b > maximumRight[a]) maximumRight[a] = b;
        }
      }
      const pairs = [];
      let best = -1;
      for (let a = maximumRight.length - 1; a >= 0; a--) {
        if (maximumRight[a] === undefined || maximumRight[a] <= best) continue;
        pairs.push([a, maximumRight[a]]);
        best = maximumRight[a];
      }
      phaseMaxima.push([mask, pairs]);
    }
    phases.push(phaseMaxima);
  }
  return {support, mode, prime, D, exact_period: period, period_prime_divisors: factors,
          phases, ordered_cells_per_phase: 2 * D * D};
}


for (const path of process.argv.slice(2)) {
  const data = JSON.parse(fs.readFileSync(path, "utf8"));
  for (const record of Array.isArray(data) ? data : [data]) {
    const {support, mode, prime} = record;
    const direct = jointFrontier(support, mode, prime);
    if (JSON.stringify(record) !== JSON.stringify(direct)) throw Error("Witness replay mismatch for " + prime);
    const grouped = groupedFrontier(support, mode, prime);
    for (let j=0; j<6; j++) for (let k=0; k<7; k++) {
      const [mask, points] = direct.phases[j][k];
      const expected = [mask, points.map(point => point.slice(0,2))];
      if (JSON.stringify(expected) !== JSON.stringify(grouped.phases[j][k])) throw Error("Grouped cross-check failed for " + prime);
    }
    process.stdout.write("Verified all 42 joint frontiers for " + prime + "\n");
  }
}
