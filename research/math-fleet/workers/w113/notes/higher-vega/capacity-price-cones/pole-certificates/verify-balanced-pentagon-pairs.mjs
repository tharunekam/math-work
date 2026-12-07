import {fileURLToPath} from 'node:url';
import {resolve} from 'node:path';

function standardPentagon() {
  return Array.from({length: 5}, (_, site) =>
    (1 << ((site + 1) % 5)) | (1 << ((site + 4) % 5)));
}

function popcount(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function optimalDoubledHalves(sites, adjacency) {
  const halves = [];
  for (let a = 0; a < 5; a++) for (let b = 0; b < a; b++) {
    const u = sites[a], v = sites[b];
    if ((adjacency[u] >> v) & 1) continue;
    for (const c of sites) {
      if (u === c || v === c) continue;
      if (popcount(adjacency[c] & ((1 << u) | (1 << v))) !== 1) continue;
      const half = new Array(adjacency.length).fill(0);
      half[u] = half[v] = 2;
      half[c] = 1;
      halves.push(half);
    }
  }
  if (halves.length !== 10) throw Error('expected ten sharp physical halves');
  return halves;
}

function classifyCriticalInteraction(rows, adjacency) {
  const edges = rows.reduce((sum, mask) => sum + popcount(mask), 0);
  if (edges === 5 && rows.every(mask => popcount(mask) === 1)) {
    const image = rows.map(mask => 31 - Math.clz32(mask));
    if (new Set(image).size === 5 &&
        image.every((v,i) => !((adjacency[v] >> image[(i+1)%5]) & 1))) {
      return 'Petersen';
    }
  }
  if (edges === 10) {
    const centers = rows.map(mask => adjacency.indexOf(mask));
    if (centers.every(v => v >= 0) && new Set(centers).size === 5 &&
        centers.every((v,i) => (adjacency[v] >> centers[(i+1)%5]) & 1)) {
      return 'aligned';
    }
  }
  throw Error('unclassified critical adjacency');
}

function verifyPairInteractions() {
  const adjacency = standardPentagon();
  const supports = Array.from({length: 32}, (_,mask) => mask)
    .filter(mask => adjacency.every((neighbors,site) =>
      !((mask >> site) & 1) || !(neighbors & mask)));
  const halves = optimalDoubledHalves([0,1,2,3,4], adjacency);
  const prices = Array.from({length: 32}, (_,mask) =>
    halves.map(half => half.reduce((sum,value,j) => sum + value*((mask >> j) & 1), 0)));
  const counts = {zero: 0, one: 0, aligned: 0, Petersen: 0};
  function visit(rows) {
    if (rows.length < 5) {
      for (const mask of supports) {
        if (rows.length && (rows.at(-1) & mask)) continue;
        if (rows.length === 4 && (rows[0] & mask)) continue;
        visit([...rows,mask]);
      }
      return;
    }
    let minimum = Infinity;
    for (const left of halves) for (let b = 0; b < halves.length; b++) {
      const cross = left.reduce((sum,value,j) => sum + value * prices[rows[j]][b], 0);
      minimum = Math.min(minimum,cross);
    }
    if (minimum === 0) counts.zero++;
    else if (minimum === 1) counts.one++;
    else if (minimum === 4) counts[classifyCriticalInteraction(rows,adjacency)]++;
    else throw Error('unexpected minimum cross energy');
  }
  visit([]);
  if ([counts.zero,counts.one,counts.aligned,counts.Petersen].join() !== '19901,5610,10,10') {
    throw Error('general pair census');
  }
  return counts;
}

function verifyPetersenEnvelope() {
  const adjacency = new Array(10).fill(0);
  function edge(a,b) { adjacency[a] |= 1 << b; adjacency[b] |= 1 << a; }
  for (let i=0;i<5;i++) {
    edge(i,(i+1)%5); edge(i+5,(i+1)%5+5); edge(i,(2*i)%5+5);
  }
  const fraction = (a,b) => b < 0 ? [-a,-b] : [a,b];
  const compare = (x,y) => x[0]*y[1]-y[0]*x[1];
  const target = [2,-4,8];
  let feasible = 0, evaluations = 0, interiorVertices = 0, attaining = false;
  for (let mask=0;mask<1024;mask++) for (let free=0;free<10;free++) {
    if ((mask >> free) & 1) continue;
    const constant = new Array(10).fill(0), slope = new Array(10).fill(0);
    for (let v=0;v<10;v++) if ((mask >> v) & 1) {
      constant[v] = v < 5 ? 2 : 0;
      slope[v] = v < 5 ? -2 : 2;
    }
    constant[free] = 5 - constant.reduce((a,b) => a+b,0);
    slope[free] = -slope.reduce((a,b) => a+b,0);
    const cap0 = free < 5 ? 2 : 0, cap1 = free < 5 ? -2 : 2;
    let left=[0,1],right=[1,2],possible=true;
    for (const [a,b] of [[constant[free],slope[free]],[cap0-constant[free],cap1-slope[free]]]) {
      if (!b) { if (a < 0) possible=false; continue; }
      const root=fraction(-a,b);
      if (b>0 && compare(root,left)>0) left=root;
      if (b<0 && compare(root,right)<0) right=root;
    }
    if (!possible || compare(left,right)>0) continue;
    feasible++;
    const poly=[0,0,0];
    for (let u=0;u<10;u++) for (let v=0;v<u;v++) if ((adjacency[u] >> v)&1) {
      poly[0]+=constant[u]*constant[v];
      poly[1]+=constant[u]*slope[v]+slope[u]*constant[v];
      poly[2]+=slope[u]*slope[v];
    }
    const difference=poly.map((v,j) => v-target[j]);
    function nonnegative([p,q]) {
      const value = difference[0]*q*q+difference[1]*p*q+difference[2]*p*p;
      if (!Number.isSafeInteger(value) || value<0) throw Error('Petersen polynomial lower bound');
      evaluations++;
    }
    nonnegative(left); nonnegative(right);
    if (difference[2]>0) {
      const critical=fraction(-difference[1],2*difference[2]);
      if (compare(left,critical)<0 && compare(critical,right)<0) {
        nonnegative(critical); interiorVertices++;
      }
    }
    if (mask===244 && free===0 && compare(left,[0,1])===0 && compare(right,[1,2])===0 &&
        difference.every(v=>v===0)) attaining=true;
  }
  if (feasible!==3020 || !attaining) throw Error('full Petersen half-polytope coverage');
  return {feasible_endpoints:feasible,polynomial_evaluations:evaluations,interior_critical_points:interiorVertices,
    normalized_unordered_energy:'(2 - 4u + 8u^2)/100',attaining_full_mask:244,attaining_partial_vertex:0};
}

export {popcount, optimalDoubledHalves, verifyPairInteractions, verifyPetersenEnvelope};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify({pair_interactions:verifyPairInteractions(),Petersen:verifyPetersenEnvelope()},null,2));
}
