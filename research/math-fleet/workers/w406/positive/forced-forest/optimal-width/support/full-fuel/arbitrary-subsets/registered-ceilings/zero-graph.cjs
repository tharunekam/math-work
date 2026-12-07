"use strict";
const {makePrimeOracle} = require("./checked-primes.cjs");

// Generate directly from any one of the already registered zero-three
// supports. Every eligible p has a unique recipe p+1 = 2^k times a
// squarefree product of ordinary factors. A used origin can never reappear.
function zeroGraph(root, cap) {
  if (!Number.isSafeInteger(cap + 1) || cap < root.b || cap > 2**50) {
    throw Error("Expected a safe integer ceiling between the root and 2^50");
  }
  const oracle = makePrimeOracle();
  let tested = 0;
  function prime(p) { tested++; return oracle.prime(p); }
  const heap = [];
  function push(row) {
    let i = heap.length;
    heap.push(row);
    while (i) {
      const k = Math.floor((i-1)/2);
      if (heap[k].p <= row.p) break;
      heap[i] = heap[k];
      i = k;
    }
    heap[i] = row;
  }
  function pop() {
    const row = heap[0], tail = heap.pop();
    if (!heap.length) return row;
    let i = 0;
    while (2*i+1 < heap.length) {
      let c = 2*i+1;
      if (c+1 < heap.length && heap[c+1].p < heap[c].p) c++;
      if (heap[c].p >= tail.p) break;
      heap[i] = heap[c];
      i = c;
    }
    heap[i] = tail;
    return row;
  }
  const origins = [], ordered = [], nodes = new Map();
  function propose(prod, mask, parents) {
    for (let k = 1, value = 2*prod; value <= cap+1; k++, value *= 2) {
      const p = value - 1;
      if (p > root.b && prime(p)) push({p,k,j:0,parents:parents.slice(),mask});
    }
  }
  propose(1,0,[]);
  for (const p of root.X) push({p,k:0,j:0,parents:[],mask:0});
  while (heap.length) {
    const row = pop();
    if (nodes.has(row.p)) throw Error("Duplicate predecessor recipe");
    if (!row.parents.length) {
      if (origins.length === 30) throw Error("Origin mask limit");
      row.mask = 2**origins.length;
      origins.push(row.p);
    }
    nodes.set(row.p,row);
    const parents = [row.p];
    function extend(start, prod, used) {
      propose(prod,used,parents);
      const divisorLimit = Math.floor((cap+1)/(2*prod));
      for (let i = start; i < ordered.length && ordered[i].p <= divisorLimit; i++) {
        const prior = ordered[i];
        if (prior.mask & used) continue;
        parents.push(prior.p);
        extend(i+1, prod*prior.p, used | prior.mask);
        parents.pop();
      }
    }
    extend(0,row.p,row.mask);
    ordered.push(row);
  }
  return {nodes,origins,tested,primality:oracle.statistics()};
}
module.exports = {zeroGraph};