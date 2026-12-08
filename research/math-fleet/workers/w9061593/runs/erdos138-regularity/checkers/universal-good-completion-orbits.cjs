"use strict";

function apTests(p) {
  const aps = new Set();
  for (let a = 0; a < p; a++) {
    for (let d = 1; d <= p; d++) {
      let sites = 0;
      for (let x = a; x < p; x += d) {
        sites |= 1 << x;
        aps.add(sites);
      }
    }
  }
  return [...aps];
}

function count(mask) {
  let n = 0;
  while (mask) { mask &= mask - 1; n++; }
  return n;
}

function orbit(template, exterior) {
  const q = exterior.length, output = [];
  for (let u = 0; u < q; u++) {
    let mask = 0;
    for (let i = 0; i < q; i++)
      if (template & (1 << i)) mask |= 1 << exterior[(i + u) % q];
    output.push(mask);
  }
  return output;
}

function goodTemplate(t, exterior, tests, logLower) {
  const q = exterior.length, outside = exterior.reduce((a,x) => a | (1 << x),0);
  for (let mask = 0; mask < 2 ** q; mask++) {
    if (count(mask) !== t) continue;
    const rows = orbit(mask, exterior);
    const everyTest = rows.every(row => tests.every(Q => {
      const b = count(Q & outside), h = count(Q), hits = count(Q & row);
      return (q * hits - t * b) ** 2 <= 3 * h * logLower * q ** 2;
    }));
    if (everyTest) return {mask,rows};
  }
  throw Error("no good orbit at certified lower logarithm");
}

function trueCube(f, s) {
  const p = f.length;
  function visit(g, n) {
    if (n) {
      let total = 0;
      for (let h = 0; h < p; h++) total += visit(g.map((v,x) => v*g[(x+h)%p]),n-1);
      return total;
    }
    let packed = 0;
    for (let h = 0; h < p; h++) {
      let corr = 0;
      for (let x = 0; x < p; x++) corr += g[x]*g[(x+h)%p];
      packed += corr ** 2;
    }
    return packed;
  }
  // This verifies exactness of every intermediate Number operation, since all intermediate
  // absolute values and partial sums are dominated by this positive worst-case bound.
  const cap = Math.max(...f.map(Math.abs));
  if (BigInt(p) ** BigInt(s+1) * BigInt(cap) ** BigInt(2 ** s) >= 2n ** 53n)
    throw Error("integer arithmetic exceeds exact mantissa");
  return BigInt(visit(f, s-2));
}

function runCase(p, M) {
  const q = p-M, exterior = [0,...Array.from({length:q-1},(_,i) => M+1+i)];
  const tests = apTests(p), logLower = p >= 11 ? 2 : 1;
  const bySize = Array.from({length:q+1},(_,t) => goodTemplate(t,exterior,tests,logLower));
  let trueTests = 0, fullInequalities = 0, strict = 0;
  for (let red = 0; red < 2**M; red++) {
    const A = red << 1, r = count(red), rem = (q*r)%M, t = Math.floor(q*r/M);
    const members = bySize[t].rows.map(b => [A|b, M-rem]);
    if (rem) for (const b of bySize[t+1].rows) members.push([A|b,rem]);
    const total = M*q, f0 = Array.from({length:p},(_,x) => x>=1 && x<=M ? M*((A>>x)&1)-r : 0);
    for (let x = 0; x < p; x++) {
      const mean = members.reduce((sum,[B,w]) => sum + w*(p*((B>>x)&1)-count(B)),0);
      if (mean*M !== total*p*f0[x]) throw Error("incorrect empirical barycenter");
    }
    for (const s of [2,3]) {
      const fScore = trueCube(f0,s), m = BigInt(2**s);
      let weighted = 0n, largest = 0n;
      for (const [B,w] of members) {
        const nB = count(B), f = Array.from({length:p},(_,x) => p*((B>>x)&1)-nB);
        const score = trueCube(f,s);
        weighted += BigInt(w)*score;
        if (score>largest) largest=score;
        trueTests++;
      }
      const lhs = weighted * BigInt(M)**m, rhs = BigInt(total)*fScore*BigInt(p)**m;
      if (lhs < rhs || largest*BigInt(M)**m < fScore*BigInt(p)**m) throw Error("Jensen failed");
      if (lhs>rhs) strict++;
      fullInequalities++;
    }
  }
  return {p,M,q,logLower,distinctAPs:tests.length,templateMasksBySize:bySize.map(e=>e.mask),
    testedInteriorColorings:2**M,trueCubeEvaluations:trueTests,fullInequalities,strict};
}

function replay() {
  return [[5,2],[7,3],[11,5],[13,6]].map(([p,M])=>runCase(p,M));
}
console.log(JSON.stringify(replay(), null, 2));
