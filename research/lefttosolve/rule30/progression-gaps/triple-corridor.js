"use strict";

// Bit i represents time i. Two 32-bit limbs suffice for d <= 22.
function isWhite(word, column) {
  let olderLow = 0, olderHigh = 0;
  let currentLow = word >>> 0, currentHigh = Math.floor(word / 2**32);
  for (let j = 2; j <= column; j++) {
    const shiftedLow = (olderLow >>> 1) | (olderHigh << 31);
    const low = shiftedLow ^ (olderLow | currentLow);
    const high = (olderHigh >>> 1) ^ (olderHigh | currentHigh);
    olderLow = currentLow;
    olderHigh = currentHigh;
    currentLow = low;
    currentHigh = high;
  }
  return (currentLow & 1) === 0;
}

// Remove edges that cannot lie on a two-sided infinite path. Vertices removed
// by this trimming cannot belong to any directed cycle or bridge two cycles.
function trim(words, width) {
  const vertexCount = 2**(width-1);
  let edges = words;
  const sizes = [edges.length];
  for (;;) {
    const sources = new Set(), targets = new Set();
    for (const word of edges) {
      sources.add(word % vertexCount);
      targets.add(Math.floor(word/2));
    }
    const next = edges.filter(word =>
      targets.has(word % vertexCount) && sources.has(Math.floor(word/2)));
    if (next.length === edges.length) break;
    edges = next;
    sizes.push(edges.length);
  }
  return {sizes, edges};
}

function recurrentClasses(words, width) {
  const vertexCount = 2**(width-1);
  const outgoing = new Map(), incoming = new Map();
  function insert(map, a, b) {
    if (!map.has(a)) map.set(a, []);
    map.get(a).push(b);
  }
  for (const word of words) {
    const a = word % vertexCount, b = Math.floor(word/2);
    insert(outgoing,a,b);
    insert(incoming,b,a);
  }
  const seen = new Set(), finish = [];
  function order(v) {
    if (seen.has(v)) return;
    seen.add(v);
    for (const w of outgoing.get(v)) order(w);
    finish.push(v);
  }
  for (const v of outgoing.keys()) order(v);
  seen.clear();
  function collect(v, component) {
    if (seen.has(v)) return;
    seen.add(v);
    component.add(v);
    for (const w of incoming.get(v)) collect(w,component);
  }
  const cycles = [];
  let internal = 0;
  for (const v of finish.reverse()) {
    if (seen.has(v)) continue;
    const component = new Set();
    collect(v,component);
    let count = 0;
    for (const a of component) {
      count += outgoing.get(a).filter(b => component.has(b)).length;
    }
    if (count === 0) continue;
    if (count !== component.size) throw Error("A recurrent class branches");
    internal += count;
    cycles.push(component.size);
  }
  return {cycleLengths:cycles.sort((a,b)=>a-b), transientEdges:words.length-internal};
}

// Test all time windows of width 2d. Construct only those already satisfying
// the 2d-column condition on all d+1 of their subwindows of width d.
function classify(d) {
  if (!Number.isInteger(d) || d < 1 || d > 22) throw Error("Use 1 <= d <= 22");
  const count = 2**d, legal = new Uint8Array(count);
  for (let w=0; w<count; w++) legal[w] = Number(isWhite(w,2*d));
  let candidates = 0;
  const edges = [];
  function extend(w,n) {
    if (n === 2*d) {
      candidates++;
      if (isWhite(w,4*d)) edges.push(w);
      return;
    }
    const suffix = Math.floor(w/2**(n-d+1));
    if (legal[suffix]) extend(w,n+1);
    if (legal[suffix+count/2]) extend(w+2**n,n+1);
  }
  for (let w=0; w<count; w++) if (legal[w]) extend(w,d);
  const core = trim(edges,2*d);
  return {d, candidates, initialEdges:edges.length, trimSizes:core.sizes,
    ...recurrentClasses(core.edges,2*d), coreWords:core.edges.slice().sort((a,b)=>a-b)};
}

// Independent small-width control. Use arrays of physical bits; compute each
// site directly; enumerate every complete width-2d input without the DFS.
function directCore(d) {
  const width = 2*d, edges=[];
  for (let w=0; w<2**width; w++) {
    let older=Array(width+1).fill(0);
    let current=Array.from({length:width+1}, (_,t)=>Math.floor(w/2**t)%2);
    let ok=true;
    for (let j=2; j<=4*d; j++) {
      const next=older.map((bit,t)=>(older[t+1]||0) ^ (bit | current[t]));
      older=current;
      current=next;
      if ((j===2*d || j===4*d) && current[0]!==0) { ok=false; break; }
    }
    if (ok) edges.push(w);
  }
  return trim(edges,width).edges.sort((a,b)=>a-b);
}

function run() {
  const rows = [];
  for (let d=1; d<=22; d++) {
    const row=classify(d);
    if (d<=7 && JSON.stringify(directCore(d))!==JSON.stringify(row.coreWords)) {
      throw Error("Independent cell-by-cell check failed at lag " + d);
    }
    rows.push(row);
  }
  return rows;
}

module.exports={classify,directCore,run};
if (require.main===module) console.log(JSON.stringify(run(),null,2));
