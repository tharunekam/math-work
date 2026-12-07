function buildSquareBranches(labels) {
  const markedPairs = [[0, 1], [0, 2], [1, 2]];
  const faces = [];
  const faceIndex = new Map();
  const clauses = [];
  function face(kind, first, second, marked) {
    const name = [kind, first, second, marked].join(",");
    if (!faceIndex.has(name)) {
      faceIndex.set(name, faces.length);
      faces.push({kind, first, second, marked});
    }
    return faceIndex.get(name);
  }
  for (let pair = 0; pair < markedPairs.length; pair++) {
    const [a, b] = markedPairs[pair];
    const left = [], right = [];
    labels.forEach((signature, i) => {
      const ab = (signature >> a) & 1, bb = (signature >> b) & 1;
      if (ab && !bb) left.push(i);
      if (bb && !ab) right.push(i);
    });
    for (const i of left) for (const j of right) {
      const low = Math.min(i, j), high = Math.max(i, j);
      clauses.push([face(0, low, high, a), face(0, low, high, b),
                    face(1, i, 0, pair), face(1, j, 0, pair)]);
    }
  }
  const incident = faces.map((_, f) => clauses.flatMap((c, i) => c.includes(f) ? [i] : []));
  function possible(cost, budget) {
    const selected = clauses.map(() => 0);
    function visit() {
      let shortest = null;
      for (let i = 0; i < clauses.length; i++) {
        if (selected[i]) continue;
        const options = clauses[i].filter(f => cost[f].every(([j, x]) => x <= budget[j]));
        if (!options.length) return false;
        if (shortest === null || options.length < shortest.length) shortest = options;
      }
      if (shortest === null) return true;
      for (const f of shortest) {
        for (const [j, x] of cost[f]) budget[j] -= x;
        for (const i of incident[f]) selected[i]++;
        if (visit()) return true;
        for (const i of incident[f]) selected[i]--;
        for (const [j, x] of cost[f]) budget[j] += x;
      }
      return false;
    }
    return visit();
  }
  return {faces, markedPairs, possible};
}

function buildCoverCatalogue(labels) {
  const n = labels.length, markedPairs = [[0, 1], [0, 2], [1, 2]];
  const faces = [], codes = new Map(), clauses = [];
  function face(a, b, c) {
    const triple = [a, b, c].sort((x, y) => x - y);
    const key = triple.join(",");
    if (!codes.has(key)) {
      codes.set(key, faces.length);
      if (triple[1] < n) {
        faces.push({kind:0, first:triple[0], second:triple[1], marked:triple[2]-n});
      } else {
        const pair = markedPairs.findIndex(([i, j]) => n+i === triple[1] && n+j === triple[2]);
        faces.push({kind:1, first:triple[0], second:0, marked:pair});
      }
    }
    return codes.get(key);
  }
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) for (const [a, b] of markedPairs) {
    const ia = (labels[i] >> a) & 1, ib = (labels[i] >> b) & 1;
    const ja = (labels[j] >> a) & 1, jb = (labels[j] >> b) & 1;
    if (ia === ib || ia === ja || ja === jb) continue;
    clauses.push([face(i, j, n+a), face(i, j, n+b), face(i, n+a, n+b), face(j, n+a, n+b)]);
  }
  if (faces.length > 30) throw Error("face mask overflow");
  const clauseMasks = clauses.map(c => c.reduce((m, f) => m | (1 << f), 0));
  let generated = new Set([0]);
  for (const clause of clauses) {
    const next = new Set();
    for (const mask of generated) {
      if (clause.some(f => mask & (1 << f))) next.add(mask);
      else for (const f of clause) next.add(mask | (1 << f));
    }
    generated = next;
  }
  const catalogue = [];
  for (const mask of generated) {
    const entries = faces.map((_, i) => i).filter(i => mask & (1 << i));
    if (entries.some(i => clauseMasks.every(c => c & (mask ^ (1 << i))))) continue;
    catalogue.push({mask, entries});
  }
  function possible(cost, budget) {
    let forbidden = 0;
    for (let f = 0; f < cost.length; f++) {
      if (cost[f].some(([j, x]) => x > budget[j])) forbidden |= 1 << f;
    }
    for (const {mask, entries} of catalogue) {
      if (mask & forbidden) continue;
      const remaining = budget.slice();
      let affordable = true;
      for (const f of entries) {
        for (const [j, x] of cost[f]) {
          if ((remaining[j] -= x) < 0) { affordable = false; break; }
        }
        if (!affordable) break;
      }
      if (affordable) return true;
    }
    return false;
  }
  return {faces, markedPairs, possible, coverCount:catalogue.length};
}

function sumMask(values, mask) {
  let total = 0;
  for (let i = 0; mask; mask >>= 1, i++) if (mask & 1) total += values[i];
  return total;
}

function floorRatio(x, y) {
  const result = Math.floor(x/y);
  if (!Number.isSafeInteger(x) || !Number.isSafeInteger(y) || !(result*y <= x && x < (result+1)*y)) {
    throw Error("outward integer division failed");
  }
  return result;
}
const ceilRatio = (x, y) => -floorRatio(-x, y);

function ceilRoot(x) {
  const result = Math.ceil(Math.sqrt(x));
  if (!Number.isSafeInteger(x) || result*result < x || (result > 0 && (result-1)**2 >= x)) {
    throw Error("square root enclosure failed");
  }
  return result;
}

function certifyMask(labels, active, local, replay, threshold = [13, 6]) {
  const n = labels.length, D = replay === "catalogue" ? 240 : 120;
  const ids = labels.map((_, i) => i), coordinates = Array.from({length:n+3}, (_, i) => i);
  const marked = [0, 1, 2], full = (1 << n) - 1, activeIds = ids.filter(i => active & (1 << i));
  const members = marked.map(j => ids.reduce((m, i) => m | (((labels[i] >> j) & 1) << i), 0));
  const totalLower = D*threshold[0]/threshold[1];
  if (!Number.isInteger(totalLower) || D%6) throw Error("nonintegral threshold grid");
  const forced = [];
  for (const i of ids) for (const j of ids) {
    if (i < j && !(labels[i] & labels[j]) && labels.includes(labels[i] | labels[j])) forced.push([i, j]);
  }
  const pack = Array.from({length:9}, (_, m) => m < 8 ?
      [2*(m&1), 2*((m>>1)&1), 2*((m>>2)&1)] : [1, 1, 1])
    .filter(w => activeIds.every(i => w.reduce((s, v, j) => s + ((labels[i] & (1<<j)) ? 0 : v), 0) <= 2));
  const constraints = [[full, totalLower, 3*D], ...members.map(m => [m,0,D]),
    ...members.map(m => [full^m,totalLower-D,n*D]), ...activeIds.map(i => [(7^labels[i])<<n,0,D])];
  const difference = local.markedPairs.map(([a, b]) => (members[a]^members[b]) & active);
  const triples = local.faces.map(f => f.kind === 0 ? [f.first,f.second,n+f.marked] :
    [f.first,n+local.markedPairs[f.marked][0],n+local.markedPairs[f.marked][1]]);
  const stats = {nodes:0, depth:0, exclusions:{linear:0, moments:0, pair:0, local:0}};
  function close(reason) { stats.exclusions[reason]++; }
  function visit(low, high, depth) {
    stats.nodes++;
    stats.depth = Math.max(stats.depth, depth);
    let budget;
    for (let round = 0; round < (replay === "catalogue" ? 5 : 7); round++) {
      const previous = low.join(",") + "/" + high.join(",");
      for (const [mask, lower, upper] of constraints) {
        const lo = sumMask(low,mask), hi = sumMask(high,mask);
        if (lo > upper || hi < lower || (mask === full && hi === lower)) return close("linear");
        for (const i of coordinates) if (mask & (1<<i)) {
          const oldLow = low[i], oldHigh = high[i];
          low[i] = Math.max(oldLow, lower-hi+oldHigh);
          high[i] = Math.min(oldHigh, upper-lo+oldLow);
        }
      }
      const rLo = members.map(m => Math.max(0,D-sumMask(high,m)));
      const rHi = members.map(m => Math.min(D,D-sumMask(low,m)));
      if (rHi.some(v => v < 0)) return close("linear");
      const phi = rHi.map((u,j) => {
        const t = Math.max(rLo[j],Math.min(u,2*D/3));
        return 4*D*t-3*t*t;
      });
      const zBLo = rLo.reduce((s,r,j) => s+low[n+j]*r, 0);
      const zBHi = Math.min(D*D/3,
        rHi.reduce((s,r,j) => s+high[n+j]*r,0),
        Math.max(...pack.map(w => ceilRatio(w.reduce((s,v,j) => s+v*rHi[j]*D,0),2))));
      const dBLo = rLo.reduce((s,r,j) => s+low[n+j]*r*r,0);
      const incoming = labels.map(sig =>
        Math.min(zBHi, rHi.reduce((s,r,j) => s+((sig & (1<<j)) ? high[n+j]*r : 0),0)));
      const hHi = labels.map((sig,i) => active & (1<<i) ?
        high[i]*Math.min(D-sumMask(low,(7^sig)<<n),ceilRoot(2*incoming[i])) : 0);
      const zALo = Math.max(0,floorRatio(zBLo,2),...forced.map(([i,j]) => floorRatio(4*low[i]*low[j],3)));
      const zAHi = Math.min(D*D/3, D*D/2-zBLo, ceilRatio(2*D**3-3*dBLo,6*D),
        ceilRatio(phi.reduce((s,v,j) => s+high[n+j]*v,0),2*D),
        ceilRatio(Math.max(...pack.map(w => w.reduce((s,v,j) => s+v*D*phi[j],0))),4*D),
        sumMask(hHi,active));
      if (zALo > zAHi || zBLo > zBHi || zALo+zBLo >= D*D/2 || hHi.some(v => v < 0)) {
        return close("moments");
      }
      for (const [i,j] of forced) {
        if (4*low[i]*low[j] > 3*zAHi) return close("pair");
        if (low[i]) high[j] = Math.min(high[j],ceilRatio(3*zAHi,4*low[i]));
        if (low[j]) high[i] = Math.min(high[i],ceilRatio(3*zAHi,4*low[j]));
      }
      if (low.some((v,i) => v > high[i])) return close("linear");
      const hLo = ids.map(i => Math.max(0,zALo-sumMask(hHi,full^(1<<i))));
      const rALo = hLo.map((v,i) => high[i] ? floorRatio(v,high[i]) : 0);
      budget = [...ids.map(i => 6*incoming[i]-3*rALo[i]**2),
        ...marked.map(j => 6*Math.min(sumMask(hHi,full^members[j]),zAHi-sumMask(hLo,members[j]))-3*rLo[j]**2),
        ...difference.map(m => 3*sumMask(high,m)),
        D**3-3*dBLo-3*ids.reduce((s,i) => s+low[i]*rALo[i]**2,0)];
      if (budget.some(v => v < 0)) return close("moments");
      if (previous === low.join(",") + "/" + high.join(",")) break;
    }
    const costs = triples.map(([a,b,c],f) => {
      const items = [[a,8*low[b]*low[c]],[b,8*low[a]*low[c]],
                     [c,8*low[a]*low[b]],[n+6,8*low[a]*low[b]*low[c]]];
      const face = local.faces[f];
      if (face.kind) items.push([n+3+face.marked,8*low[a]]);
      return items;
    });
    if (!local.possible(costs,budget)) return close("local");
    let split = -1, longest = -1;
    for (const i of coordinates) {
      const width = high[i]-low[i];
      if (width <= 2) continue;
      const score = width*(i<n ? (replay==="catalogue" ? 3 : 4) : 2);
      if (score>longest || (replay==="catalogue" && score===longest)) {
        longest=score;
        split=i;
      }
    }
    if (split<0) throw Error("unresolved real box "+JSON.stringify({labels,active,low,high}));
    const middle=floorRatio(low[split]+high[split],2), left=high.slice(), right=low.slice();
    left[split]=middle; right[split]=middle;
    if (replay==="catalogue") {
      visit(right,high.slice(),depth+1);
      visit(low.slice(),left,depth+1);
    } else {
      visit(low.slice(),left,depth+1);
      visit(right,high.slice(),depth+1);
    }
  }
  visit([...labels.map(t => [1,2,4].includes(t) ? totalLower-2*D : 0),0,0,0],
        coordinates.map(() => D),0);
  const leafCount = Object.values(stats.exclusions).reduce((s,v)=>s+v,0);
  if (2*leafCount !== stats.nodes+1) throw Error("incomplete subdivision");
  return {labels,activeMask:active,...stats};
}

import {readFileSync} from "node:fs";
const receipt = JSON.parse(readFileSync(new URL("three-marked-mass-result.json",import.meta.url),"utf8"));
const patterns = [[1,2,4],[1,2,4,7],[1,2,4,3],[1,2,4,3,7],[1,2,4,3,5],[1,2,4,3,5,7]];
for (const replay of ["branch","catalogue"]) {
  const records=[];
  for (const labels of patterns) {
    const local = replay==="branch" ? buildSquareBranches(labels) : buildCoverCatalogue(labels);
    for (let active=0;active<1<<labels.length;active++) records.push(certifyMask(labels,active,local,replay));
  }
  const expected=receipt.replays[replay];
  if (JSON.stringify(records)!==JSON.stringify(expected.masks)) throw Error("receipt mismatch");
  const totalNodes=records.reduce((s,x)=>s+x.nodes,0);
  if (totalNodes!==expected.totalNodes || records.length!==168) throw Error("incomplete replay");
  console.log(JSON.stringify({replay,totalNodes,activationMasks:records.length,remaining:0}));
}
