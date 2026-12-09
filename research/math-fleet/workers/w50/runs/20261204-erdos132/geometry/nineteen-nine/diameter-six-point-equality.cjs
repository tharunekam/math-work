'use strict';

// For distinct A, B, C, P, E, F, the equalities
// AC = BE = CE = CF = D, AP = BP = BF = L,
// AB = CP = S, and AF = PE = T imply
// (T^2 - BC^2) * (D^2 - L^2) * (D^2 - S^2) = 0.
// Leaf198SixPoint.lean and the H253 integer certificate give the identity.
// When L and S are below the diameter, this forces BC = T.

function diameterSixPoint(n, diameters, rankCount = 9) {
 const edge = Array.from({length:n}, () => []);
 const neighbors = Array.from({length:n}, () => []);
 let serial = 0;
 for (let a = 0; a < n; a++) {
  for (let b = a + 1; b < n; b++) edge[a][b] = edge[b][a] = serial++;
 }
 const top = 1 << (rankCount - 1), diameterSet = new Set();
 for (const [a,b] of diameters) {
  neighbors[a].push(b);
  neighbors[b].push(a);
  diameterSet.add(edge[a][b]);
 }
 const patterns = [];
 for (let C = 0; C < n; C++) for (const E of neighbors[C]) {
  for (const B of neighbors[E]) {
   if (B === C) continue;
   for (const A of neighbors[C]) for (const F of neighbors[C]) {
    const named = [A,B,C,E,F];
    if (new Set(named).size !== 5) continue;
    for (let P = 0; P < n; P++) {
     if (named.includes(P)) continue;
     const lEdges = [edge[A][P], edge[B][P], edge[B][F]];
     const sEdges = [edge[A][B], edge[C][P]];
     const lowerEdges = [...lEdges, ...sEdges];
     if (lowerEdges.some(e => diameterSet.has(e))) continue;
     patterns.push({
      diameters:[edge[A][C], edge[B][E], edge[C][E], edge[C][F]],
      lEdges, sEdges, lowerEdges,
      tEdges:[edge[A][F], edge[P][E]],
      target:edge[B][C]
     });
    }
   }
  }
 }
 const singleton = mask => mask && !(mask & (mask - 1));

 function step(domains) {
  let changed = false;
  function forced(indices) {
   const value = domains[indices[0]];
   return singleton(value) && indices.every(e => domains[e] === value) ? value : 0;
  }
  function retain(e, mask) {
   const value = domains[e] & mask;
   if (!value) return false;
   if (value !== domains[e]) {
    domains[e] = value;
    changed = true;
   }
   return true;
  }
  function unequalGroup(indices) {
   for (const e of indices) {
    const value = forced(indices.filter(j => j !== e));
    if (value && !retain(e, ~value)) return false;
   }
   return true;
  }
  for (const p of patterns) {
   if (p.diameters.some(e => domains[e] !== top)) continue;
   if (p.lowerEdges.some(e => domains[e] & top)) continue;
   const L = forced(p.lEdges), S = forced(p.sEdges), T = forced(p.tEdges);
   if (L && S && T && !retain(p.target, T)) {
    return {ok:false, rule:'six-point-diameter-equality'};
   }
   if (T && !(domains[p.target] & T)) {
    if (S && !unequalGroup(p.lEdges)) return {ok:false, rule:'six-point-diameter-equality'};
    if (L && !unequalGroup(p.sEdges)) return {ok:false, rule:'six-point-diameter-equality'};
   }
   if (L && S) {
    const [a,b] = p.tEdges, A = domains[a], B = domains[b];
    if (singleton(A) && !(domains[p.target] & A) && !retain(b, ~A)) {
     return {ok:false, rule:'six-point-diameter-equality'};
    }
    if (singleton(B) && !(domains[p.target] & B) && !retain(a, ~B)) {
     return {ok:false, rule:'six-point-diameter-equality'};
    }
   }
  }
  return {ok:true, changed};
 }
 step.patternCount = patterns.length;
 return step;
}
module.exports = {diameterSixPoint};
