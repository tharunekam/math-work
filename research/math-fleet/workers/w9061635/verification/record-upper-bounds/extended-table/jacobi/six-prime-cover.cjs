"use strict";

function gcd(a, b) {
  while (b !== 0) {
    const remainder = a % b;
    a = b;
    b = remainder;
  }
  return a;
}

function inverse(a, modulus) {
  let left = 1, right = 0, b = modulus;
  while (b !== 0) {
    const quotient = Math.floor(a / b);
    [a, b] = [b, a - quotient * b];
    [left, right] = [right, left - quotient * right];
  }
  if (a !== 1) throw new Error("noninvertible residue");
  return ((left % modulus) + modulus) % modulus;
}

function idempotents(primes, modulus) {
  let roots = [0];
  let product = 1;
  for (const prime of primes) {
    if (modulus % prime !== 0) continue;
    const basis = modulus / prime * inverse((modulus / prime) % prime, prime);
    roots = roots.concat(roots.map(root => (root + basis) % modulus));
    product *= prime;
  }
  if (product !== modulus || roots.some(root => root * (root - 1) % modulus !== 0)) {
    throw new Error("invalid CRT root table");
  }
  return roots;
}

function exactMaximum(primes) {
  const modulus = primes.reduce((a, p) => a * p, 1);
  if (modulus * modulus >= Number.MAX_SAFE_INTEGER) throw new Error("unsafe integer domain");
  const tables = new Map();
  let maximum = 0, worst = [], operations = 0;
  for (let u = 0; u < modulus; u++) {
    const reduced = modulus / gcd(u, modulus);
    let best = 1;
    if (reduced > 1) {
      let roots = tables.get(reduced);
      if (!roots) {
        roots = idempotents(primes, reduced);
        tables.set(reduced, roots);
      }
      const inv = inverse(u % reduced, reduced);
      best = reduced;
      for (const root of roots) {
        const j = root * inv % reduced;
        if (j > 0 && j < best) best = j;
        operations++;
      }
    }
    for (const prime of primes) {
      const residue = best * (u % prime) % prime;
      if (residue !== 0 && residue !== 1) throw new Error("failed exact replay");
    }
    if (best > maximum) {
      maximum = best;
      worst = [u];
    } else if (best === maximum) worst.push(u);
  }
  for (const u of worst) {
    for (let j = 1; j < maximum; j++) {
      if (primes.every(prime => {
        const residue = j * (u % prime) % prime;
        return residue === 0 || residue === 1;
      })) throw new Error("claimed maximum is not sharp");
    }
  }
  return {primes, modulus, maximum, worst, operations, checked_residues: modulus};
}

function greedyCover(primes, limit) {
  const modulus = primes.reduce((a, p) => a * p, 1);
  const divisors = new Uint32Array(modulus);
  const inverseValues = new Uint32Array(modulus);
  const roots = new Map();
  for (let u = 0; u < modulus; u++) {
    const reduced = modulus / gcd(u, modulus);
    divisors[u] = reduced;
    inverseValues[u] = reduced === 1 ? 0 : inverse(u % reduced, reduced);
    if (!roots.has(reduced)) roots.set(reduced, idempotents(primes, reduced));
  }
  function eachEdge(callback) {
    for (let u = 0; u < modulus; u++) {
      const reduced = divisors[u], inv = inverseValues[u];
      for (const root of roots.get(reduced)) {
        let first = root * inv % reduced;
        if (first === 0) first = reduced;
        for (let j = first; j <= limit; j += reduced) callback(u, j);
      }
    }
  }
  const countsJ = new Uint32Array(limit + 1);
  const countsU = new Uint32Array(modulus);
  let edgeCount = 0;
  eachEdge((u, j) => { countsJ[j]++; countsU[u]++; edgeCount++; });
  const startsJ = new Uint32Array(limit + 2);
  const startsU = new Uint32Array(modulus + 1);
  for (let i = 0; i < countsJ.length; i++) startsJ[i + 1] = startsJ[i] + countsJ[i];
  for (let i = 0; i < countsU.length; i++) startsU[i + 1] = startsU[i] + countsU[i];
  const entriesJ = new Uint32Array(edgeCount);
  const entriesU = new Uint32Array(edgeCount);
  const nextJ = startsJ.slice(), nextU = startsU.slice();
  eachEdge((u, j) => {
    entriesJ[nextJ[j]++] = u;
    entriesU[nextU[u]++] = j;
  });
  const heap = [];
  function push(pair) {
    let at = heap.length;
    heap.push(pair);
    while (at > 0) {
      const parent = (at - 1) >> 1;
      if (heap[parent][0] >= pair[0]) break;
      heap[at] = heap[parent];
      at = parent;
    }
    heap[at] = pair;
  }
  function pop() {
    const result = heap[0], value = heap.pop();
    if (heap.length > 0) {
      let at = 0;
      while (2 * at + 1 < heap.length) {
        let child = 2 * at + 1;
        if (child + 1 < heap.length && heap[child + 1][0] > heap[child][0]) child++;
        if (heap[child][0] <= value[0]) break;
        heap[at] = heap[child];
        at = child;
      }
      heap[at] = value;
    }
    return result;
  }
  for (let j = 1; j <= limit; j++) push([countsJ[j], j]);
  const covered = new Uint8Array(modulus);
  const assigned = new Uint32Array(modulus);
  const multipliers = [];
  let remaining = modulus;
  while (remaining > 0) {
    const [count, j] = pop();
    if (countsJ[j] !== count) {
      push([countsJ[j], j]);
      continue;
    }
    if (count === 0) throw new Error("uncovered residue");
    multipliers.push(j);
    for (let at = startsJ[j]; at < startsJ[j + 1]; at++) {
      const u = entriesJ[at];
      if (covered[u] !== 0) continue;
      covered[u] = 1;
      assigned[u] = j;
      remaining--;
      for (let edge = startsU[u]; edge < startsU[u + 1]; edge++) countsJ[entriesU[edge]]--;
    }
  }
  for (let u = 0; u < modulus; u++) {
    if (assigned[u] < 1 || assigned[u] > limit || !multipliers.includes(assigned[u])) {
      throw new Error("invalid multiplier");
    }
    for (const prime of primes) {
      const residue = assigned[u] * (u % prime) % prime;
      if (residue !== 0 && residue !== 1) throw new Error("per-prime verification failed");
    }
  }
  return {primes, modulus, limit, multipliers, edge_count: edgeCount, checked_residues: modulus};
}

function jacobi(a, n) {
  if (n <= 0 || n % 2 === 0) throw new Error("invalid Jacobi denominator");
  a = ((a % n) + n) % n;
  let sign = 1;
  while (a !== 0) {
    while (a % 2 === 0) {
      a /= 2;
      if (n % 8 === 3 || n % 8 === 5) sign = -sign;
    }
    [a, n] = [n, a];
    if (a % 4 === 3 && n % 4 === 3) sign = -sign;
    a %= n;
  }
  return n === 1 ? sign : 0;
}

function verify() {
  const primes = [3, 5, 7, 11, 13, 17];
  const maximum = exactMaximum(primes);
  const cover = greedyCover(primes, maximum.maximum);
  const character = {denominator: 47519, factors: [19, 41, 61], symbols: []};
  if (character.factors.reduce((a, p) => a * p, 1) !== character.denominator) {
    throw new Error("character factorization mismatch");
  }
  for (const p of character.factors) {
    for (let divisor = 2; divisor * divisor <= p; divisor++) {
      if (p % divisor === 0) throw new Error("nonprime character factor");
    }
  }
  for (const p of [-1, 2, ...primes]) {
    const symbol = jacobi(p, character.denominator);
    if (symbol !== (p === -1 ? -1 : 1)) throw new Error("character mismatch");
    character.symbols.push([p, symbol]);
  }
  return {maximum, cover, character, native_lean_verdict: null};
}

if (typeof module !== "undefined" && require.main === module) {
  console.log(JSON.stringify(verify(), null, 2));
}
