"use strict";

function carrySets(T) {
  const runs = [];
  for (const t of T) {
    const last = runs[runs.length - 1];
    if (last && t === last[1] + 1) last[1] = t;
    else {
      if (last && t <= last[1]) throw Error("strict ordering required");
      runs.push([t, t]);
    }
  }
  const free = [], lost = [], output = [];
  for (let i = 0; i < runs.length;) {
    let j = i + 1;
    while (j < runs.length && runs[j][0] === runs[j - 1][1] + 2) ++j;
    let b = i;
    while (b < j && runs[b][0] === runs[b][1]) {
      const e = runs[b++][0];
      free.push(e);
      output.push(e, e + 1);
    }
    if (b < j) {
      const a = runs[b][0];
      for (let k = b; k < j; ++k) {
        if (k > b) lost.push(runs[k][0]);
        for (let t = runs[k][0]; t <= runs[k][1]; ++t) {
          if (t !== a + 1 && (k === b || t !== runs[k][0])) output.push(t);
        }
      }
      output.push(runs[j - 1][1] + 2);
    }
    i = j;
  }
  return {free, lost, output};
}

function unmatched(free, lost) {
  let j = free.length - 1, accepted = 0;
  for (let i = lost.length - 1; i >= 0; --i) {
    if (j >= 0 && free[j] > lost[i]) { --j; ++accepted; }
  }
  return [lost.length - accepted, free.length - accepted];
}

function sum(xs) { return xs.reduce((a, b) => a + b, 0); }
function assert(ok) { if (!ok) throw Error("verification failed"); }
function same(a, b) { return a.length === b.length && a.every((v, i) => v === b[i]); }
function bits(x) {
  const out = [];
  for (let i = 0; x > 0; ++i, x = Math.floor(x / 2)) if (x % 2) out.push(i);
  return out;
}
function bitsBig(x) {
  const out = [];
  for (let i = 0; x; ++i, x >>= 1n) if (x & 1n) out.push(i);
  return out;
}
function maskBig(xs) { return xs.reduce((v, x) => v + (1n << BigInt(x)), 0n); }

function verify() {
  let masks = 0, oddAdjacent = 0, narrowOrdered = 0, boundaryTruncated = 0;
  let narrowNeedsOdd = 0, nonemptyDefects = 0, bothEndBits = 0;
  let withInternalSingleton = 0, wide = 0, orderIntervals = 0, matchedCases = 0;
  let centroidIntervals = 0, zeroCentroidThreshold = 0;
  const pow = [1n];
  for (let r = 1; r <= 55; ++r) pow.push(2n * pow[r - 1]);
  for (let word = 1; word < 2 ** 20; word += 2) {
    const offsets = bits(word), R = offsets[offsets.length - 1] + 1;
    const T = offsets.map(e => e + R), n = T.length;
    const Z = carrySets(T), P = bits(3 * word).map(e => e + R);
    assert(same(P,Z.output));
    assert(P.length === n + Z.free.length - Z.lost.length);
    assert(sum(P) - sum(T) === n + Z.lost.length + sum(Z.free) - sum(Z.lost));
    ++masks;
    if (Z.lost.length) ++nonemptyDefects;
    if (Z.lost.some(t => !T.includes(t + 1))) ++withInternalSingleton;

    if (n >= 5 && n % 2 && T.some((t,i) => i && t === T[i - 1] + 1)) {
      ++oddAdjacent;
      const g = Z.lost.length, u = Z.free.length, K = 2*R+2;
      const [a,b] = unmatched(Z.free,Z.lost);
      let running = 0, worst = 0;
      for (let t = 2*R-1; t >= R; --t) {
        if (Z.free.includes(t)) --running;
        if (Z.lost.includes(t)) ++running;
        worst = Math.max(worst, running);
      }
      assert(a === worst && u - g === b - a);
      if (a < g) ++matchedCases;
      let H = 0;
      const offset = g + sum(Z.free) - sum(Z.lost);
      while (u-g+H < 0 || offset+K*H+H*(H-1)/2 < 0) ++H;
      assert(H <= g);
      if (H === 0) ++zeroCentroidThreshold;
      const B = Math.max(0,g-u,u-g+H-1);
      for (let h = 0; h <= g+2; ++h) {
        const c = P.length+h, diff = sum(P)-sum(T)+K*h+h*(h-1)/2;
        const ord = Math.abs(c - (n+2));
        if (b+2*h >= 2*a) { assert(c>=n && diff>=n); }
        else {
          assert(ord <= a+2 && Math.max(c,n+2)<=n+a+2 && R >= n+ord-2);
          ++orderIntervals;
        }
        if (h >= H) assert(c >= n && diff >= n);
        else {
          assert(ord <= B+2 && Math.max(c,n+2)<=n+B+2 && R >= n+ord-2);
          ++centroidIntervals;
        }
      }
      const h0 = P.length % 2 ? 0 : 1;
      const resources = [...Z.free, ...(h0 ? [2*R + 2] : [])];
      const shift = resources.length - Z.lost.length;
      if (shift >= 0 && Z.lost.every((v,i) => v <= resources[i + shift])) {
        assert(P.length + h0 >= n);
        assert(sum(P) + (2 * R + 2) * h0 >= sum(T) + n);
        ++narrowOrdered;
        if (Z.free.length < Z.lost.length) ++narrowNeedsOdd;
      }
    }
    // Vary the cutoff independently. Here some multiplied input bits reach K or K+1.
    const r = Math.max(1, R - 4), k = 2*r + 2;
    const all = offsets.map(e => r + e);
    const lo = all.filter(v => v < k), hi = all.filter(v => v >= k);
    const D = carrySets(lo), top = D.output.filter(p => p >= k);
    const lowWord = Number((3n * maskBig(all)) % pow[k]);
    const forced = bits(lowWord), h0 = forced.length % 2 ? 0 : 1;
    assert(same(forced,D.output.filter(v => v < k)));
    assert(forced.length === all.length - hi.length + D.free.length - D.lost.length - top.length);
    const diff = all.length + D.lost.length + sum(D.free) - sum(D.lost)
      - sum(top) - sum(hi) - hi.length;
    assert(sum(forced) - sum(all) === diff);
    if (top.length) ++boundaryTruncated;
    if (top.length === 2) ++bothEndBits;
    assert(top.length <= 1);
    if (hi.length && all.length >= 5 && r >= 2 &&
        D.free.length + h0 >= D.lost.length + top.length + hi.length &&
        D.lost.length + sum(D.free) + k*h0 >= sum(D.lost) + sum(top) + sum(hi) + hi.length) {
      assert(forced.length + h0 >= all.length && sum(forced) + k*h0 >= sum(all) + all.length);
      ++wide;
    }
  }
  let directLarge = 0, remoteExamples = 0;
  for (let d = 2; d <= 256; d += 2) {
    const offsets = [];
    let e = 0;
    for (let j = 0; j <= d; ++j) {
      const length = 2 + 2*((j*j + 5*j + d) % 5);
      for (let i = 0; i < length; ++i) offsets.push(e++);
      ++e; // one missing index until the next run
    }
    ++e; // separate the free-singleton suffix from the dense core
    for (let j = 0; j < d-1; ++j) { offsets.push(e); e += 2 + j%3; }
    const R = e, T = offsets.map(t => R + t), z = carrySets(T);
    assert(T.length % 2 === 1 && z.lost.length === d && z.free.length === d-1);
    assert(same(z.output,bitsBig(3n*maskBig(T))));
    const resources = [...z.free,2*R+2];
    assert(z.lost.every((t,i) => resources[i] > t));
    assert(sum(z.output) + (2*R+2) >= sum(T) + T.length);
    ++directLarge;
  }
  for (let m = 5; m <= 1001; m += 2) {
    const R = 2*m, K = 2*R + 2, A = (3*m*m - m - 4)/2;
    const low = Array.from({length:m},(_,j)=>R+2*j);
    const z = carrySets(low);
    assert(A >= K && low[low.length-1] < 2*R && z.free.length === m && z.lost.length === 0);
    assert(sum(z.free) === 3*m*m-m && 2*A+3 <= sum(z.free));
    assert(z.output.length >= m+2 && sum(z.output) >= sum(low)+2*A+1+m+2);
    ++remoteExamples;
  }
  return {maskWidth:20,masks,nonemptyDefects,withInternalSingleton,oddAdjacent,narrowOrdered,
    narrowNeedsOdd,matchedCases,orderIntervals,zeroCentroidThreshold,centroidIntervals,boundaryTruncated,bothEndBits,wide,irregularDenseExamples:directLarge,remoteExamples};
}
if (typeof module !== "undefined" && !module.parent) process.stdout.write(JSON.stringify(verify(),null,2)+"\n");
