/* Exhaustive restricted residue covers for a gap with surviving endpoints 0 and g.
   Run with Node.js 20+: node unrestricted-spectrum.cjs
   All set calculations are exact unsigned binary word operations. */
"use strict";

function isPrime(n) {
  for (let d = 2; d*d <= n; d++) if (n % d === 0) return false;
  return n >= 2;
}

function pop(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return Math.imul((x + (x >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
}

function feasible(g, primeBudget) {
  const size = g - 1, words = Math.ceil(size/32), groups = [];
  for (let p = 2; p < g; p++) {
    if (!isPrime(p)) continue;
    const options = [];
    for (let r = 1; r < p; r++) {
      if (r === g % p) continue;
      const sites = [];
      for (let n = r; n < g; n += p) sites.push(n-1);
      if (sites.length < 2) continue;
      const bits = new Int32Array(words);
      for (const n of sites) bits[n >>> 5] |= 1 << (n & 31);
      options.push({r,sites,bits});
    }
    if (options.length) groups.push({p,options});
  }
  const full = new Int32Array(words).fill(-1);
  if (size % 32) full[words-1] = (1 << (size % 32))-1;
  let nodes = 0, witness = null;
  const selected = [];

  function visit(index, uncovered, count, budget) {
    nodes++;
    if (count <= budget) {
      const singles = [];
      for (let i=0;i<size;i++) if (uncovered[i>>>5] & (1 << (i&31))) singles.push(i+1);
      witness = {selected:selected.map(x=>x.slice()),singles};
      return true;
    }
    if (budget === 0 || index === groups.length) return false;
    const histogram = new Int32Array(count+1);
    const live = new Int32Array(words), choices = [];
    let usefulPrimes = 0;
    for (let j = index; j < groups.length; j++) {
      let cap = 1;
      for (const option of groups[j].options) {
        let gain = 0;
        for (const pos of option.sites)
          if (uncovered[pos>>>5] & (1 << (pos&31))) gain++;
        if (gain < 2) continue;
        if (j === index) choices.push([gain,option]);
        cap = Math.max(cap,gain);
        for (let w=0;w<words;w++) live[w] |= uncovered[w] & option.bits[w];
      }
      if (cap > 1) { histogram[cap-1]++; usefulPrimes++; }
    }
    let liveCount = 0;
    for (const word of live) liveCount += pop(word);
    const need = count-budget;
    let room = Math.min(budget,usefulPrimes,liveCount-need);
    if (room <= 0) return false;
    let savings = 0;
    for (let gain=histogram.length-1; gain>0 && room>0; gain--) {
      const used = Math.min(room,histogram[gain]);
      savings += gain*used;
      room -= used;
    }
    if (savings < need) return false;

    choices.sort((a,b)=>b[0]-a[0]);
    for (const [gain,option] of choices) {
      const next = new Int32Array(words);
      for (let w=0;w<words;w++) next[w]=uncovered[w] & ~option.bits[w];
      selected.push([groups[index].p,option.r]);
      if (visit(index+1,next,count-gain,budget-1)) return true;
      selected.pop();
    }
    return visit(index+1,uncovered,count,budget);
  }
  const answer = visit(0,full,size,primeBudget);
  return {g,k:primeBudget,answer,nodes,witness};
}

const exceptions = [[6,20],[8,32],[14,86],[14,88],[15,98],[19,146],[20,166],[20,170],
  [20,172],[21,182],[21,186],[21,188],[22,194]];

if (typeof module !== "undefined" && require.main === module) {
  if (!feasible(22,6).answer || feasible(20,6).answer) throw Error("small control mismatch");
  for (const [k,g] of exceptions) {
    const result = feasible(g,k);
    if (result.answer) throw Error(JSON.stringify(result));
    console.log(JSON.stringify(result));
  }
}
