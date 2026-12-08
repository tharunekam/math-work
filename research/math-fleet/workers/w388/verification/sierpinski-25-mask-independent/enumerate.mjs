/** Count the 25 canonical R2 masked candidates, without a search for primality or decompositions. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function hash(data) { return createHash("sha256").update(data).digest("hex"); }
function readMasks(source) {
  const theorem = source.slice(source.lastIndexOf("def H2 : Prop :="));
  const start = theorem.indexOf("([(11,");
  const stop = theorem.indexOf("] : List", start);
  assert.ok(start >= 0 && stop > start);
  const rows = [...theorem.slice(start, stop).matchAll(/\((\d+),(\d+)\)/g)].map(match => {
    const prime = Number(match[1]);
    const mask = BigInt(match[2]);
    const allowed = new Uint8Array(prime);
    for (let i = 0; i < prime; i++) {
      const residue = (278460 * i + 1) % prime;
      allowed[i] = Number((mask >> BigInt(residue)) & 1n);
    }
    const count = allowed.reduce((sum, b) => sum + b, 0);
    return { prime, mask, allowed, count };
  });
  assert.equal(rows.length, 25);
  assert.equal(new Set(rows.map(row => row.prime)).size, 25);
  return rows.sort((a, b) => a.count * b.prime - b.count * a.prime);
}

function makeTable(rows) {
  const modulus = rows.reduce((a, row) => a * row.prime, 1);
  const lookup = new Uint8Array(modulus).fill(1);
  for (const row of rows) {
    for (let r = 0; r < row.prime; r++) {
      if (row.allowed[r]) continue;
      for (let k = r; k < modulus; k += row.prime) lookup[k] = 0;
    }
  }
  return lookup;
}

function enumerate(rows, bound) {
  let stride = 1;
  let base = [0];
  for (const row of rows.slice(0, 6)) {
    const next = [];
    for (let block = 0; block < row.prime; block++) {
      const start = block * stride;
      for (const offset of base) {
        const k = start + offset;
        if (row.allowed[k % row.prime]) next.push(k);
      }
    }
    base = next;
    stride *= row.prime;
  }
  assert.equal(stride, 1511115847);
  assert.equal(base.length, 1777440);
  const wheel = Uint32Array.from(base);
  base = null;
  const cuts = [6, 10, 13, 16, 18, 20, 22, 25];
  const tables = cuts.slice(1).map((cut, i) => makeTable(rows.slice(cuts[i], cut)));
  const [a,b,c,d,e,f,g] = tables;
  const [A,B,C,D,E,F,G] = tables.map(t => t.length);
  const kmax = Number((bound - 1n) / 278460n);
  assert.ok(Number.isSafeInteger(kmax));
  assert.equal(BigInt(kmax), (bound - 1n) / 278460n);
  const survivors = [];
  for (let start = 0; start <= kmax; start += stride) {
    const room = kmax - start;
    for (let i = 0; i < wheel.length; i++) {
      if (wheel[i] > room) break;
      const k = start + wheel[i];
      if (a[k%A] && b[k%B] && c[k%C] && d[k%D] && e[k%E] && f[k%F] && g[k%G]) survivors.push(k);
    }
  }
  for (let i = 0; i < survivors.length; i++) {
    assert.ok(i === 0 || survivors[i] > survivors[i-1]);
    const p = 278460n * BigInt(survivors[i]) + 1n;
    for (const row of rows) assert.equal((row.mask >> (p % BigInt(row.prime))) & 1n, 1n);
  }
  return survivors;
}

function summarize(indices) {
  const ks = indices.map(k => String(k) + "\n").join("");
  const ps = indices.map(k => String(278460n * BigInt(k) + 1n) + "\n").join("");
  return { count: indices.length, first_k: indices[0], last_k: indices.at(-1),
    indices_sha256: hash(ks), denominators_sha256: hash(ps), index_utf8_bytes: ks.length };
}

const parent = readFileSync(process.argv[2], "utf8");
assert.equal(hash(parent), "fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544");
const rows = readMasks(parent);
const indices = enumerate(rows, 10n ** 17n);
for (const exponent of [15, 16, 17]) {
  const max = Number((10n ** BigInt(exponent) - 1n) / 278460n);
  const hits = indices.filter(k => k <= max);
  console.log(JSON.stringify({exponent, with_unit: summarize(hits), without_unit: summarize(hits.filter(k => k > 0))}));
}
