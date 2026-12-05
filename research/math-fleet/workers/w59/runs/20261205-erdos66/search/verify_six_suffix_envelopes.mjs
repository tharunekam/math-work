// Recompute the H4382 maximal survivors whose six removed donor points are
// all at least 2800. Run with Node.js from any directory.
import { readFileSync } from "node:fs";

const witness = JSON.parse(readFileSync(new URL("intermediate/horizon-4382.json", import.meta.url)));
const target = readFileSync(new URL("../receipts/six-maximal-survivors-numeric-order.tsv", import.meta.url), "utf8");
const H = witness.horizon;
const cutoff = 2800;
const points = witness.elements;
const donor = new Uint8Array(H + 1);
const original = new Int16Array(H + 1);
const lower = new Int16Array(H + 1);
const upper = new Int16Array(H + 1);
for (const d of points) donor[d] = 1;
for (const a of points) for (const b of points) {
  if (a + b <= H) original[a + b]++;
}
for (let n = 64; n <= H; n++) {
  const k = 31 - Math.clz32(n + 1);
  const radius = Math.ceil(Math.sqrt(k));
  lower[n] = 2 * (k - radius);
  upper[n] = 2 * (k + radius);
}
if (H !== 4382 || original[H] !== upper[H] + 8) throw Error("unexpected donor");

const possibleDeletes = points.filter(d => d >= cutoff);
const seamDonors = [], otherDonors = [];
for (const [i, d] of possibleDeletes.entries()) {
  (donor[H-d] ? seamDonors : otherDonors).push(i);
}

// With only high donors removed, a violation below the cutoff cannot be
// repaired. Every candidate left by this test is above H/2. For the other
// rows strictly below H, its gain is either zero or two. A violated ceiling
// is repaired exactly when a deleted high donor participates in that row.
const candidates = [], blockedRows = [], fullMask = [];
for (let x = 0; x < H; x++) {
  if (donor[x]) continue;
  const bad = [];
  for (let n = 64; n < H; n++) {
    const gain = 2 * (n >= x ? donor[n-x] : 0) + Number(n === 2*x);
    if (original[n] + gain > upper[n]) bad.push(n);
  }
  if (bad.some(n => n < cutoff)) continue;
  if (2*x <= H || x + cutoff <= H || bad.length >= 31) throw Error("unsupported linear domain");
  candidates.push(x);
  blockedRows.push(bad);
  fullMask.push(2 ** bad.length - 1);
}
const hits = possibleDeletes.map(d => Int32Array.from(blockedRows, bad => {
  let mask = 0;
  for (const [j, n] of bad.entries()) {
    if (n >= d && donor[n-d]) mask |= 1 << j;
  }
  return mask;
}));
const rowCandidates = Array.from({length: H+1}, () => []);
for (const [j, x] of candidates.entries()) {
  for (const a of points) {
    const n = x+a;
    if (n <= H) rowCandidates[n].push(j);
  }
}

// Each deleted partner independently costs two ordered representations.
// Track only rows that could fall below their lower bounds after six losses.
const lossBudget = Int16Array.from(original, (r, n) =>
  n < 64 ? 100 : Math.floor((r-lower[n])/2));
const affected = possibleDeletes.map(d =>
  points.map(a => d+a).filter(n => n <= H && lossBudget[n] < 6));
const loss = new Uint8Array(H+1);
const deficient = [], selected = [], survivors = [];
let tested = 0;

function choose(domain, need, from, done) {
  if (need === 0) {
    done();
    return;
  }
  for (let i = from; i <= domain.length-need; i++) {
    const d = domain[i];
    const before = deficient.length;
    selected.push(d);
    for (const n of affected[d]) {
      if (++loss[n] === lossBudget[n]+1) deficient.push(n);
    }
    choose(domain, need-1, i+1, done);
    for (const n of affected[d]) loss[n]--;
    deficient.length = before;
    selected.pop();
  }
}

function test(seams) {
  tested++;
  const [a, b, c, d, e, f] = selected.map(i => hits[i]);
  function eligible(j) {
    // At H, four broken seam pairs leave the donor precisely at the ceiling.
    if (seams === 4 && donor[H-candidates[j]]) return false;
    return (a[j] | b[j] | c[j] | d[j] | e[j] | f[j]) === fullMask[j];
  }
  for (const n of deficient) {
    let need = loss[n] - lossBudget[n];
    for (const j of rowCandidates[n]) {
      if (eligible(j) && --need === 0) break;
    }
    if (need > 0) return;
  }
  let count = 0;
  for (let j = 0; j < candidates.length; j++) if (eligible(j)) count++;
  const deletion = selected.map(i => possibleDeletes[i]).sort((x, y) => x-y);
  survivors.push([...deletion, count]);
}

for (let seams = 4; seams <= 6; seams++) {
  choose(seamDonors, seams, 0, () => choose(otherDonors, 6-seams, 0, () => test(seams)));
}
survivors.sort((a, b) => {
  for (let i = 0; i < 6; i++) if (a[i] !== b[i]) return a[i]-b[i];
  return 0;
});
const actual = survivors.map(row => row.join("\t")).join("\n") + "\n";
if (tested !== 2215213 || actual !== target) throw Error("suffix enumeration differs");
console.log(`Checked ${tested} six-deletion sets; ${survivors.length} maximal survivors agree in every column.`);
