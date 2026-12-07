"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const { Rational } = require("../minimum-price-horizons.cjs");

if (!process.argv[2]) throw Error("Pass the path to W114's original high47.cjs");
const { check } = require(path.resolve(process.argv[2]));
const read = name => JSON.parse(fs.readFileSync(path.join(__dirname, name), "utf8"));
const Q = (a, b) => new Rational(a, b);
const primes = [23,137,547];

function prime(n) {
  if (n < 2) return false;
  for (let i = 2; i * i <= n; i++) if (n % i === 0) return false;
  return true;
}

function children(st, cutoff) {
  const result = [];
  const factors = st.X;
  for (let mask = 0; mask < 2 ** factors.length; mask++) {
    const base = factors.reduce((v, p, i) => mask & (1 << i) ? v * BigInt(p) : v, 1n);
    for (let k = 1, v = 2n * base; v <= BigInt(cutoff); k++, v *= 2n) {
      const q = Number(v-1n);
      if (q <= st.b || primes.includes(q) || !prime(q)) continue;
      const X = factors.filter((_, i) => !(mask & (1 << i))).concat([q]);
      result.push({level:st.level-1, b:q, c:0, D:String(BigInt(st.D) << BigInt(k)), X});
    }
  }
  return result.sort((a,b) => a.b-b.b);
}

function available(st) {
  const P = st.X.reduce((v, p) => v * BigInt(p), 1n);
  return Q(1).minus(Q(st.D, 6n*P)).minus(Q(1, 2097153)).minus(Q(1, 1n << 100n));
}
const tail = e => Q(8, 3n*((1n << BigInt(e))-2n));

for (const record of read("absolute-optima.json")) {
  const { state:st, witness:w } = record;
  assert.equal(st.c, 0);
  assert(w.H < 2097153);
  assert.equal(w.z, 524288);
  assert(w.e > 19);
  assert(prime(2**19-1));
  assert.deepEqual(children(st, w.z), w.children);
  assert(check(st, w));
  const free = available(st);
  const row = free.minus(Q(2*st.X.length, w.H-1));
  const prior = free.minus(Q(2*st.X.length, w.H-2));
  assert(prior.n < 0n);
  assert(row.minus(tail(w.e)).n > 0n);
  assert(row.minus(tail(w.e-1)).n < 0n);
  assert.deepEqual(prior.toJSON(), record.preceding_horizon_slack_without_tail);
  assert.deepEqual(row.minus(tail(w.e)).toJSON(), record.attained_strict_slack);
  assert.deepEqual(row.minus(tail(w.e-1)).toJSON(), record.preceding_exponent_slack);
  console.log("Global", st.b, "H", w.H, "e", w.e, "z", w.z, "children", w.children.length);
}

for (const {state:st, front} of read("finite-cutoff-frontiers.json").states) {
  assert(prime(8191));
  let previous = front[0].cutoff[0]-1;
  for (const row of front) {
    const [lo,hi] = row.cutoff;
    assert.equal(lo, previous+1);
    previous = hi;
    assert(hi <= 8191);
    const occupied = new Set();
    let mandatory = Q(0);
    for (const charge of row.mandatory_prime_charges) {
      const {q,k,U} = charge;
      assert(k >= 1 && U.length > 0 && q >= hi && prime(q));
      for (const p of U) {
        assert(st.X.includes(p) && !occupied.has(p));
        occupied.add(p);
      }
      assert.equal(BigInt(q+1), (1n << BigInt(k)) * U.reduce((a,p) => a*BigInt(p),1n));
      mandatory = mandatory.plus(Q(2,q-1));
    }
    const remaining = st.X.filter(p => !occupied.has(p));
    assert.deepEqual(remaining, row.remaining_price_floors);
    const H = row.least_horizon;
    assert(H < 2097153);
    const free = available(st).minus(tail(13)).minus(mandatory);
    const slack = free.minus(Q(2*remaining.length, H-1));
    const below = free.minus(Q(2*remaining.length, H-2));
    assert(slack.n > 0n && below.n <= 0n);
    assert.deepEqual(slack.toJSON(), row.slack);
    assert.deepEqual(below.toJSON(), row.slack_below);
    for (const z of [lo,hi]) {
      const kids=children(st,z);
      assert.deepEqual(kids.map(x => x.b), row.children);
      assert(check(st,{z,H,e:13,scale:row.scale,rate:row.rate,costs:row.prices,children:kids}));
    }
    console.log("Window", st.b, lo, hi, "H", H, "children", row.children.length);
  }
  assert.equal(previous,8191);
}
