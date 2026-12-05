// Run with node pentagon_spectral_rank_entropy_check.js
"use strict";

const pop = new Uint8Array(1 << 8);
for (let x = 1; x < pop.length; x++) pop[x] = pop[x >> 1] + (x & 1);
function assert(condition, message) { if (!condition) throw new Error(message); }

function enumerate(n, totals) {
  const pairs = [];
  for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) pairs.push([i,j]);
  const full = (1 << n) - 1;
  for (let graph = 0; graph < (1 << pairs.length); graph++) {
    const adj = Array(n).fill(0);
    const edges = [];
    for (let j=0; j<pairs.length; j++) {
      if (!(graph & (1 << j))) continue;
      const [u,v] = pairs[j];
      adj[u] |= 1 << v;
      adj[v] |= 1 << u;
      edges.push([u,v]);
    }
    if (pairs.some(([u,v])=>pop[adj[u] & adj[v]] > 1)) continue;
    totals.graphs++;
    const alpha = new Uint8Array(1 << n);
    const ind = [];
    let maxDeg = 0;
    for (const nb of adj) maxDeg = Math.max(maxDeg, pop[nb]);
    let mass = 0, sumZ = 0, inverseZ = 0, occNeighbors = 0;
    for (let s=0; s<=full; s++) {
      if (s) {
        const bit = s & -s;
        const v = 31-Math.clz32(bit);
        alpha[s] = Math.max(alpha[s ^ bit], 1 + alpha[(s ^ bit) & ~adj[v]]);
      }
      if (alpha[s] !== pop[s]) continue;
      ind.push(s);
      mass += pop[s];
      for (let v=0; v<n; v++) {
        const exterior = s & ~(adj[v] | (1 << v));
        let z = 0;
        for (let u=0; u<n; u++) if ((adj[v] & (1 << u)) && !(adj[u] & exterior)) z++;
        sumZ += z;
        inverseZ += 1 << (n-z);
        occNeighbors += pop[s & adj[v]];
      }
    }
    assert(sumZ <= 6*occNeighbors && occNeighbors <= maxDeg*mass, "mean available-neighbor bound");
    assert(inverseZ <= 2*(1 << n)*mass, "hard-core pointwise lower bound after averaging");
    totals.hardCoreStates += ind.length;
    const maxima = ind.filter(s=>pop[s] === alpha[full]);
    totals.maximumSets += maxima.length;
    for (const I of maxima) {
      const a = pop[I];
      const supports = adj.map(neighbors=>neighbors & I);
      let last = 0;
      for (let k=1; k<=a; k++) {
        let B = 0;
        for (let v=0; v<n; v++) {
          if (!(I & (1 << v)) && pop[supports[v]] <= k) B |= 1 << v;
        }
        if (B === last) continue;
        last = B;
        const m = pop[B];
        const bEdges = edges.filter(([u,v])=>(B & (1 << u)) && (B & (1 << v)));
        let shared = 0;
        for (const [u,v] of bEdges) if (supports[u] & supports[v]) shared++;
        // Each anchor has sampling probability 1/2 and r=2^-k.
        // Unconditional vertex coins thin each eligible vertex from rank j to rank k.
        let exponent = a;
        for (let v=0; v<n; v++) if (B & (1 << v)) exponent += k-pop[supports[v]];
        const unit = 2 ** exponent;
        let massV=0, massE=0, massAlpha=0, total=0;
        for (let T = I; ; T = (T-1)&I) {
          let eligible=0;
          for (let v=0; v<n; v++) if ((B & (1 << v)) && !(supports[v] & ~T)) eligible |= 1 << v;
          for (let X=eligible; ; X=(X-1)&eligible) {
            let weight = 1;
            for (let v=0; v<n; v++) {
              const bit=1<<v;
              if (!(B & bit)) continue;
              const d = 2 ** (k-pop[supports[v]]);
              if (!(eligible & bit)) weight *= d;
              else if (!(X & bit)) weight *= d-1;
            }
            if (weight > 0) {
              const size=pop[X];
              const e=bEdges.reduce((sum,[u,v])=>sum+Number(Boolean((X & (1<<u)) && (X & (1<<v)))),0);
              assert(alpha[X] <= pop[T], "sample violates maximum-set exchange");
              massV += weight*size;
              massE += weight*e;
              massAlpha += weight*alpha[X];
              total += weight;
              totals.positiveOutcomes++;
            }
            if (!X) break;
          }
          if (!T) break;
        }
        const rDen=2**k;
        assert(total === unit && massV*rDen === unit*m, "marginal normalization");
        assert(massE*rDen*rDen === unit*(bEdges.length+shared), "nonuniform-rank edge marginal");
        assert(2*massE*rDen*rDen <= unit*(2*bEdges.length + m*(rDen-1)), "edge excess bound");
        assert(2*massAlpha <= unit*a, "averaged maximum-set exchange");
        totals.sampleLaws++;
        if (shared) totals.lawsWithSharedEdges++;
      }
    }
  }
}
const totals={graphs:0, hardCoreStates:0, maximumSets:0, sampleLaws:0, lawsWithSharedEdges:0, positiveOutcomes:0};
for(let n=1;n<=6;n++) enumerate(n,totals);
console.log(JSON.stringify(totals,null,2));
