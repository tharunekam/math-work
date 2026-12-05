// Prove or exhibit repairs with seven original donors removed from a suffix.
// Usage: node verify_seven_suffix.mjs MINIMUM [EXCLUSIVE_UPPER_FOR_SMALLEST]
// All eligible insertions must lie above half the horizon and must not pair
// with a removed donor. These facts are checked directly for the chosen MINIMUM.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const donorPath = new URL("intermediate/horizon-4382.json", import.meta.url);
const bytes = readFileSync(donorPath);
if (createHash("sha256").update(bytes).digest("hex") !==
    "db3db915742f778658770dbd13527932908fa90de2734c62a1fb78c179a7f447")
  throw Error("wrong donor input");
const {horizon: H, elements: points} = JSON.parse(bytes);
const minimum = Number(process.argv[2] || 3000);
const before = Number(process.argv[3] || H+1);
if (!Number.isInteger(minimum) || !Number.isInteger(before) ||
    minimum <= H/2 || minimum >= before || before > H+1) throw Error("invalid interval");

const donor = new Uint8Array(H+1), original = new Int16Array(H+1);
const lower = new Int16Array(H+1), upper = new Int16Array(H+1);
for (const d of points) donor[d] = 1;
for (const a of points) for (const b of points) {
  if (a+b <= H) original[a+b]++;
}
for (let n=64; n<=H; n++) {
  const k = 31-Math.clz32(n+1), radius = Math.ceil(Math.sqrt(k));
  lower[n] = 2*(k-radius);
  upper[n] = 2*(k+radius);
}
if (original[H] !== upper[H]+8) throw Error("wrong initial seam");

const pool = points.filter(d => d >= minimum), seam = [], ordinary = [];
for (const [i,d] of pool.entries()) (donor[H-d] ? seam : ordinary).push(i);
const candidates = [], blockers = [], requiredMask = [];
for (let x=0; x<H; x++) {
  if (donor[x]) continue;
  const violations = [];
  for (let n=64; n<H; n++) {
    const gain = 2*(n>=x ? donor[n-x] : 0) + Number(n===2*x);
    if (original[n]+gain > upper[n]) violations.push(n);
  }
  if (violations.some(n => n < minimum)) continue;
  if (2*x <= H || x+minimum <= H || violations.length >= 31)
    throw Error("this lower cutoff requires non-linear or wider row handling");
  candidates.push(x);
  blockers.push(violations);
  requiredMask.push(2**violations.length-1);
}
const hits = pool.map(d => Int32Array.from(blockers, row => {
  let mask = 0;
  for (const [j,n] of row.entries()) if (n>=d && donor[n-d]) mask |= 1 << j;
  return mask;
}));
const options = Array.from({length: H+1}, () => []);
for (const [j,x] of candidates.entries()) {
  for (const a of points) {
    if (a+x > H) break;
    options[a+x].push(j);
  }
}
// A high deletion costs two distinct ordered pairs on every affected row.
const allowance = Int16Array.from(original, (r,n) =>
  n<64 ? 100 : Math.floor((r-lower[n])/2));
const affected = pool.map(d => points.map(a => d+a).filter(n => n<=H && allowance[n]<7));
const losses = new Uint8Array(H+1), deficient = [], selection = [];
const stats = {minimum, before, tested: 0, maximalSurvivors: 0, nodes: 0, maximumNodes: 0, feasible: 0};

function booleanSearch(variables, needs, caps, width) {
  const sizes = variables.map(v => v.length);
  const incident = Array.from({length: width}, () => []);
  for (const [i,v] of variables.entries()) for (const j of v) incident[j].push(i);
  const values = new Int8Array(width).fill(-1), trail = [];
  let nodes = 0, witness = null;
  function set(j, value, queue) {
    values[j] = value;
    trail.push(j);
    for (const i of incident[j]) {
      sizes[i]--; needs[i]-=value; caps[i]-=value;
      queue.push(i);
    }
  }
  function undo(mark) {
    while (trail.length > mark) {
      const j = trail.pop(), value = values[j];
      for (const i of incident[j]) {
        sizes[i]++; needs[i]+=value; caps[i]+=value;
      }
      values[j] = -1;
    }
  }
  function visit(queue) {
    nodes++;
    for (let q=0; q<queue.length; q++) {
      const i = queue[q];
      if (caps[i] < 0 || needs[i] > sizes[i]) return false;
      if (sizes[i] === 0) continue;
      const forced = needs[i] === sizes[i] ? 1 : caps[i] === 0 ? 0 : -1;
      if (forced >= 0) for (const j of variables[i]) if (values[j] < 0) set(j, forced, queue);
    }
    let row = -1, best = Infinity;
    for (let i=0; i<variables.length; i++) if (needs[i] > 0) {
      const cost = sizes[i]-needs[i]+0.02*sizes[i];
      if (cost < best) { best=cost; row=i; }
    }
    if (row < 0) {
      witness = Array.from(values, x => x===1);
      return true;
    }
    let pick = -1, bestScore = -Infinity;
    for (const j of variables[row]) if (values[j]<0) {
      let score=0;
      for (const i of incident[j]) {
        if (needs[i]>0) score += 1/(sizes[i]-needs[i]+1);
        if (caps[i]<sizes[i]) score += 0.15/(caps[i]+1);
      }
      if (score>bestScore) { bestScore=score; pick=j; }
    }
    if (pick<0) throw Error("missing branch variable");
    const mark = trail.length;
    for (const value of [1,0]) {
      const queue = [];
      set(pick,value,queue);
      if (visit(queue)) return true;
      undo(mark);
    }
    return false;
  }
  visit(variables.map((_,i)=>i));
  return {nodes, witness};
}

function test(seams) {
  stats.tested++;
  const [a,b,c,d,e,f,g] = selection.map(i => hits[i]);
  function legal(j) {
    return (seams>4 || !donor[H-candidates[j]]) &&
      (a[j]|b[j]|c[j]|d[j]|e[j]|f[j]|g[j]) === requiredMask[j];
  }
  for (const n of deficient) {
    let need = losses[n]-allowance[n];
    for (const j of options[n]) if (legal(j) && --need===0) break;
    if (need>0) return;
  }
  stats.maximalSurvivors++;
  const kept = new Set(points);
  const deleted = selection.map(i => pool[i]).sort((x,y)=>x-y);
  for (const d of deleted) kept.delete(d);
  const baseCount = original.slice();
  for (const d of deleted) for (const y of points) {
    if (d+y>H) break;
    baseCount[d+y]-=2;
  }
  const free = candidates.filter((_,j)=>legal(j));
  const byRow = Array.from({length:H+1},()=>[]);
  for (const [i,x] of free.entries()) for (const y of points) {
    if (x+y>H) break;
    if (kept.has(y)) byRow[x+y].push(i);
  }
  const vars=[], floors=[], ceilings=[];
  for (let n=64;n<=H;n++) {
    const l=Math.ceil((lower[n]-baseCount[n])/2);
    const u=Math.floor((upper[n]-baseCount[n])/2);
    if (l>byRow[n].length || u<0) throw Error("incorrect upper envelope");
    if (l>0 || u<byRow[n].length) { vars.push(byRow[n]); floors.push(l); ceilings.push(u); }
  }
  const {nodes,witness} = booleanSearch(vars,floors,ceilings,free.length);
  stats.nodes+=nodes;
  stats.maximumNodes=Math.max(stats.maximumNodes,nodes);
  if (witness) {
    const inserted=free.filter((_,i)=>witness[i]), support=[...kept,...inserted];
    const counts=new Int16Array(H+1);
    for (const a of support) for (const b of support) if (a+b<=H) counts[a+b]++;
    for (let n=64;n<=H;n++) {
      if (counts[n]<lower[n] || counts[n]>upper[n]) throw Error("claimed witness fails a row");
    }
    stats.feasible++;
    console.log(JSON.stringify({deleted,inserted}));
  }
}

function withPoint(i, f) {
  const mark=deficient.length;
  selection.push(i);
  for (const n of affected[i]) if (++losses[n] === allowance[n]+1) deficient.push(n);
  f();
  for (const n of affected[i]) losses[n]--;
  deficient.length=mark;
  selection.pop();
}
function choose(group, from, need, done) {
  if (need===0) { done(); return; }
  for (let k=from;k<=group.length-need;k++) {
    withPoint(group[k], () => choose(group,k+1,need-1,done));
  }
}
for (let i=0;i<pool.length && pool[i]<before;i++) {
  const already=donor[H-pool[i]];
  const possibleSeam=seam.filter(j=>j>i), possibleOther=ordinary.filter(j=>j>i);
  withPoint(i, () => {
    for (let j=4-already;j<=6;j++) {
      choose(possibleSeam,0,j,() => choose(possibleOther,0,6-j,() => test(j+already)));
    }
  });
}
console.log(JSON.stringify(stats));
