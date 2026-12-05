import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { gunzipSync } from 'node:zlib';

// A certificate supplies only the moduli and the expected survivor counts.
// Every digit preimage, quadratic residue table and exponent class is rebuilt.
const files = process.argv.slice(2);
if (files.length === 0) throw new Error('Usage: node verify.mjs certificate.json [...]');

function integer(x) {
  if (typeof x === 'bigint') return x;
  if (typeof x === 'number') assert(Number.isSafeInteger(x), 'inexact JSON integer');
  else assert.equal(typeof x, 'string');
  return BigInt(x);
}
function isqrt(n) {
  assert(n >= 0n);
  if (n < 2n) return n;
  let v = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  while (true) {
    const w = (v + n / v) >> 1n;
    if (w >= v) return v;
    v = w;
  }
}
function inverseWalks(y) {
  const digits = [...y.toString()].map(Number);
  const results = new Set();
  // Start from the unknown final digit and follow the absolute differences backwards.
  function recurse(i, last, suffix) {
    if (i < 0) {
      if (last) results.add(`${last}:${BigInt(suffix)}`);
      return;
    }
    for (let predecessor = 0; predecessor < 10; predecessor++) {
      if (Math.abs(predecessor - last) === digits[i]) recurse(i - 1, predecessor, `${last}${suffix}`);
    }
  }
  for (let last = 0; last < 10; last++) recurse(digits.length - 1, last, '');
  return results;
}

// For each modulus store the affine maps z -> 10^(2^i) z + R_{2^i},
// R_t=(10^t-1)/9. Their composition never divides a modular residue by 9.
const moduli = new Map();
function modularData(p) {
  if (moduli.has(p)) return moduli.get(p);
  assert(Number.isSafeInteger(p) && p >= 2 && Number.isSafeInteger(2*p*p), 'unsafe modulus');
  const square = new Uint8Array(p);
  for (let k = 0; k < p; k++) square[(k*k) % p] = 1;
  const powers = [10 % p], ones = [1];
  function repeat(h) {
    let ten = 1, rep = 0, i = 0;
    while (h > 0n) {
      if (i === powers.length) {
        const x = powers[i-1], z = ones[i-1];
        powers.push((x*x) % p); ones.push((z*(x+1)) % p);
      }
      if (h & 1n) { rep = (rep*powers[i]+ones[i]) % p; ten = (ten*powers[i]) % p; }
      h >>= 1n; i++;
    }
    return [ten, rep];
  }
  const data = {square, repeat}; moduli.set(p, data);return data;
}
function isSquareDiscriminant(b, s, widthPower, h, p) {
  const {square,repeat} = modularData(p);
  const t = repeat(h)[1];
  const q = Number(widthPower % BigInt(p));
  const suffix = Number(s % BigInt(p));
  const value = (((Number(b)*t) % p)*q + suffix) % p;
  return Boolean(square[(8*value+1) % p]);
}

function verify(filename) {
  const input = readFileSync(filename);
  const contents = filename.endsWith('.gz') ? gunzipSync(input) : input;
  const data = JSON.parse(contents.toString('utf8'));
  const limit = integer(data.exponent_upper_bound), small = data.small_max;
  assert(Number.isSafeInteger(small) && small >= 0);
  const [lo, hi] = data.indices; assert(Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && lo >= 1 && lo <= hi);
  assert.equal(data.rows.length, hi - lo + 1);
  // e>8/3 gives an entirely integer upper bound on log(x).
  const J = integer(hi), x = 304819200n*(80n*J*(J+1n)/2n+63n);
  let a = 1n, b0 = 1n, exponent = 0n;
  while (a <= x*b0) { a *= 8n; b0 *= 3n; exponent++; }
  assert(5n*x*exponent**2n < limit, 'the printed Mordell cutoff does not follow from this coarse integer estimate');
  const counts = {patterns:0, five:0, modular:0, unresolved:0, small_hits:0, retained_large_class_lists:0};
  const hits = [], incomplete = [];
  for (let i=0; i<data.rows.length; i++) {
    const output = data.rows[i], j = lo+i; assert.equal(output.j,j);
    const y = BigInt(j)*(BigInt(j)+1n)/2n; assert.equal(integer(output.y),y);
    const all = inverseWalks(y), widthPower = 10n**BigInt(String(y).length);
    assert.equal(output.rows.length, all.size);
    for (const r of output.rows) {
      const b = integer(r.b), s = integer(r.suffix);
      assert(all.delete(`${b}:${s}`), 'missing or repeated inverse path'); counts.patterns++;
      let word = 0n;
      const found = [];
      for (let h=1; h<=small; h++) {
        word = 10n*word+b;
        const m=word*widthPower+s, disc=8n*m+1n, root=isqrt(disc);
        if (root*root === disc) {
          const n = (root-1n)/2n;
          assert.equal(n*(n+1n)/2n, m);
          const digits = [...m.toString()].map(Number);
          const outputDigits = digits.slice(1).map((digit,i) => Math.abs(digit-digits[i]));
          assert.equal(BigInt(outputDigits.join('')), y);
          found.push([h,n.toString(),m.toString()]);
          hits.push([j,h,n.toString(),m.toString()]);
        }
      }
      assert.deepEqual(found,r.small_hits.map(([h,[n,m]])=>[h,integer(n).toString(),integer(m).toString()]));
      counts.small_hits+=found.length;
      if (r.method==='five') {
        const p=15625, h=BigInt(small+1);
        // Raising h by 1 changes m by b*10^(width+h), identically zero modulo p.
        assert.equal((widthPower*10n**h)%BigInt(p),0n);
        assert(!isSquareDiscriminant(b,s,widthPower,h,p));counts.five++;continue;
      }
      assert(r.method==='modular' || r.method==='unresolved');
      let current=[0n], period=1n;
      for (const [factor, tests, count] of r.trace) {
        assert(Number.isSafeInteger(factor) && factor>=1);assert(Number.isSafeInteger(count)&&count>=0);
        const next=[];
        for (let t=0; t<factor; t++) for (const previous of current) next.push(BigInt(t)*period+previous);
        current=next;period*=BigInt(factor);
        for (const p of tests) {
          assert.deepEqual(modularData(p).repeat(period),[1,0], 'the exponent shift must fix both 10^h and the repunit');
          current=current.filter(h=>isSquareDiscriminant(b,s,widthPower,h,p));
        }
        assert.equal(current.length,count);
      }
      const norm = x=>x.map(integer).sort((a,b)=>a<b?-1:a>b?1:0).map(String);
      assert.deepEqual(norm(current),norm(r.residues));
      const closed=!current.length || (period>limit && current.every(h=>h<=BigInt(small) || h>=limit));
      assert.equal(r.method==='modular',closed);
      counts[r.method]++;
      if (current.length && closed) counts.retained_large_class_lists++;
      if (!closed && incomplete.at(-1)!==j) incomplete.push(j);
    }
    assert.equal(all.size,0);
  }
  console.log(JSON.stringify({file:filename,indices:[lo,hi],certified_complete_indices:hi-lo+1-incomplete.length,unresolved_indices:incomplete,...counts,hits}));
}
for (const file of files) verify(file);
