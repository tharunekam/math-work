
function popcount(value) {
  let result = 0;
  for (; value; value &= value - 1) result++;
  return result;
}
function chooseTwo(value) { return value * (value - 1) / 2; }
function collectMasks(n, size) {
  const output = [];
  for (let mask = 0; mask < (1 << n); mask++) if (popcount(mask) === size) output.push(mask);
  return output;
}
function verifyRestricted67(parents) {
  const n = 9, full = (1 << n) - 1;
  const oldTriples = collectMasks(n, 3), newTriples = collectMasks(n+1, 3);
  const fourSets = collectMasks(n+1, 4);
  const tripleParts = newTriples.map(mask => {
    const vertices = [];
    for (let i = 0; i <= n; i++) if (mask & (1 << i)) vertices.push(i);
    return vertices;
  });
  const fourTriples = fourSets.map(mask => {
    const sub = [];
    for (let bits = mask; bits; bits &= bits-1) sub.push(mask ^ (bits & -bits));
    return sub;
  });
  const total = {parents:0, rowAssignments:0, rowNodes:0, attachments:0, tetrahedraRejected:0, survivors:0};
  const perParent = [];
  for (let parentIndex = 0; parentIndex < parents.length; parentIndex++) {
    const ordinary = new Set(parents[parentIndex]);
    if (ordinary.size !== 48 || parents[parentIndex].length !== 48) throw Error("bad parent size");
    for (const mask of collectMasks(n,4)) {
      let count=0;
      for (let bits=mask; bits; bits &= bits-1) if (ordinary.has(mask ^ (bits & -bits))) count++;
      if (count === 4) throw Error("tetrahedron in parent");
    }
    const domains = [];
    for (let vertex=0; vertex<n; vertex++) {
      const forbidden = parents[parentIndex].filter(t => t & (1<<vertex)).map(t => t ^ (1<<vertex));
      const choices = [];
      for (let mask=0; mask<=full; mask++) {
        if (mask & (1<<vertex)) continue;
        if (forbidden.some(pair => (mask & pair) === pair)) continue;
        choices.push({mask, degree:popcount(mask), forks:chooseTwo(popcount(mask))});
      }
      domains.push(choices);
    }
    const row = Array(n).fill(0);
    const stats = {parentIndex, rowAssignments:0, rowNodes:0, attachments:0, tetrahedraRejected:0, survivors:0};
    function checkRows() {
      let forks=0;
      for (let i=0; i<n; i++) {
        for (let j=i+1; j<n; j++) if ((row[i] & (1<<j)) && (row[j] & (1<<i))) throw Error("opposite arcs");
      }
      for (const triple of oldTriples) {
        let centres=0;
        for (let bits=triple; bits; bits &= bits-1) {
          const bit=bits & -bits, i=31-Math.clz32(bit);
          if ((row[i] & (triple ^ bit)) === (triple ^ bit)) centres++;
        }
        if (centres > 1 || ordinary.has(triple) === Boolean(centres)) throw Error("bad parent orientation");
        forks += centres;
      }
      if (forks !== 36) throw Error("wrong parent forks");
    }
    function attach() {
      stats.rowAssignments++;
      checkRows();
      const incomingDegree = new Uint16Array(1<<n);
      for (let mask=1; mask<=full; mask++) {
        const bit=mask & -mask, vertex=31-Math.clz32(bit);
        incomingDegree[mask] = incomingDegree[mask ^ bit] + popcount(row[vertex]);
      }
      for (let incoming=0; incoming<=full; incoming++) {
        const available=full ^ incoming;
        for (let outgoing=available;; outgoing=(outgoing-1)&available) {
          if (incomingDegree[incoming] + chooseTwo(popcount(outgoing)) === 17) {
            stats.attachments++;
            const lifted = row.map((mask,i) => mask | ((incoming & (1<<i)) ? (1<<n) : 0)).concat([outgoing]);
            const isOrdinary = new Uint8Array(1<<(n+1));
            let edges=0;
            for (let t=0; t<newTriples.length; t++) {
              const triple=newTriples[t];
              let fork=false;
              for (const vertex of tripleParts[t]) {
                const destinations=triple ^ (1<<vertex);
                if ((lifted[vertex] & destinations) === destinations) fork=true;
              }
              if (!fork) {isOrdinary[triple]=1; edges++;}
            }
            if (edges !== 67) throw Error("lift edge count");
            let tetrahedron=false;
            for (const triples of fourTriples) {
              if (triples.every(t=>isOrdinary[t])) {tetrahedron=true; break;}
            }
            if (tetrahedron) stats.tetrahedraRejected++;
            else {stats.survivors++; throw Error("surviving E67 extension");}
          }
          if (outgoing === 0) break;
        }
      }
    }
    function visit(assigned, forks) {
      stats.rowNodes++;
      if (forks > 36) return;
      if (assigned === full) {if (forks === 36) attach(); return;}
      let selected=-1, selectedDomain=null, upper=forks;
      for (let vertex=0; vertex<n; vertex++) {
        if (assigned & (1<<vertex)) continue;
        let blocked=0;
        for (let j=0; j<n; j++) if ((assigned & (1<<j)) && (row[j] & (1<<vertex))) blocked |= 1<<j;
        const available=domains[vertex].filter(choice => !(choice.mask & blocked));
        let maximum=0;
        for (const choice of available) maximum=Math.max(maximum,choice.forks);
        upper+=maximum;
        if (selectedDomain === null || available.length < selectedDomain.length) {
          selected=vertex; selectedDomain=available;
        }
      }
      if (upper < 36) return;
      for (const choice of selectedDomain) {
        row[selected]=choice.mask;
        visit(assigned | (1<<selected), forks+choice.forks);
      }
      row[selected]=0;
    }
    visit(0,0);
    perParent.push(stats);
    total.parents++;
    for (const key of ["rowAssignments","rowNodes","attachments","tetrahedraRejected","survivors"]) total[key]+=stats[key];
  }
  return {total,perParent};
}

module.exports = {verifyRestricted67};
