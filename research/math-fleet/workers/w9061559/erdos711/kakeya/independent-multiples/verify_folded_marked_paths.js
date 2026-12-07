"use strict";
// Node.js 20 or newer. No package dependencies.
const gcd = (a, b) => b ? gcd(b, a % b) : a;
const mod = (a, b) => ((a % b) + b) % b;
const must = (value, label) => { if (!value) throw new Error(label); };
const inc = (map, key, count = 1) => map.set(key, (map.get(key) || 0) + count);
const pair = (a, b) => a + "," + b;

function verify(config, t, totals) {
  const {X, L, H, J, variant} = config;
  const primes = [3, 5, 7, 11, 13];
  const marks = t === 1 ? primes : primes.flatMap((p, i) => primes.slice(0, i).map(f => f * p));
  const rows = [];
  const incidence = new Map();
  for (let e = Math.floor(X / 2) + 1; e <= X; ++e) {
    const cluster = variant === 0 ? 0 : variant === 1 ? e % 3 - 1 : (e % 5 === 0 ? -1 : 1);
    const anchor = cluster * 147149002340 + (variant === 0 ? 0 : 100 * variant);
    const start = e * (Math.floor(anchor / e) - Math.floor(L / 2) + mod(e, 5) - 2);
    const sites = Array.from({length:L}, (_, i) => start + e * i);
    const row = {e, start, sites};
    rows.push(row);
    for (const u of sites) {
      if (!incidence.has(u)) incidence.set(u, []);
      incidence.get(u).push(row);
    }
  }
  const truePairs = new Map(), originals = new Map(rows.map(row => [row.e,row]));
  for (const row of rows)
    for (const u of row.sites) for (const w of row.sites)
      if (u !== w) inc(truePairs,pair(u,w));
  const high = u => (incidence.get(u) || []).length >= H;
  const originalCapped = [];
  for (const e of rows) {
    for (let i = 0; i < L; ++i) {
      const u = e.sites[i];
      if (!high(u)) continue;
      const partners = incidence.get(u).filter(d => d !== e && marks.some(q => e.e % q === 0 && d.e % q === 0));
      if (partners.length < J) continue;
      for (let j = i % 2; j < L; j += 2) {
        if (i === j) continue;
        const w = e.sites[j], x = e.sites[(i + j) / 2];
        if (!high(x) || !high(w)) continue;
        for (const d of partners.slice(0, J)) originalCapped.push({e:e.e, d:d.e, u, x, w});
      }
    }
  }
  totals.scenarios++;
  totals.originalCappedPaths += originalCapped.length;
  for (const q of marks.filter(q => rows.some(row => row.e % q === 0))) {
    const M = q * Math.ceil((X * L + 1) / q);
    must(M > X * L && M <= 2 * X * L, "modulus range");
    const R = new Map(), degrees = new Map(), folded = new Map();
    const qRows = [];
    for (const row of rows) {
      const lift = mod(row.start, M) - row.start;
      const sites = row.sites.map(u => u + lift);
      const copies = [-1, 0, 1].map(j => new Set(sites.map(u => u + j * M)));
      for (const site of sites) must(site >= 0 && site < 2 * M, "primary range");
      const f = {e:row.e, start:sites[0], lift, sites, copies, set:new Set(sites)};
      folded.set(row.e, f);
      for (const copy of copies)
        for (const site of copy)
          if (site >= 0 && site < 2 * M) inc(degrees, site);
      if (row.e % q !== 0) continue;
      qRows.push(f);
      for (const v of sites)
        for (const w of sites)
          if (v !== w) inc(R, pair(v, w));
    }
    let first = 0, second = 0, factorial = 0;
    for (const n of R.values()) { first += n; second += n * n; }
    for (const e of qRows) for (const f of qRows) if (e !== f) {
      const common = e.sites.filter(u => f.set.has(u)).length;
      factorial += common * (common - 1);
      // If two hits exist, k(k-1) <= 2(XL/lcm(e,f))^2.
      const period = e.e * f.e / gcd(e.e, f.e);
      must(common * (common - 1) * period ** 2 <= 2 * (X * L) ** 2, "pair spacing");
      totals.orderedRowPairs++;
    }
    must(first === qRows.length * L * (L - 1) && second - first === factorial, "factorial identity");
    let denom = 1n;
    for (let h = 1; h <= Math.floor(X / q); ++h) denom *= BigInt(h);
    let sumSigma = 0n;
    for (const e of qRows)
      for (let h = 1; h <= e.e / q; ++h)
        if ((e.e / q) % h === 0) sumSigma += denom / BigInt(h);
    must(BigInt(second) * denom <= 33n * BigInt(L * L) * sumSigma, "normalized collision estimate");
    const vq = [...degrees].filter(([site, deg]) => deg >= H && site % q === 0).map(([site]) => site);
    let energy = 0;
    for (const d of qRows) {
      const residue = new Map();
      for (const site of vq) inc(residue, mod(site, d.e));
      let eSum = 0;
      for (const cnt of residue.values()) eSum += cnt * cnt;
      energy += eSum;
      for (const j of [-1, 0, 1]) {
        const offset = d.start + j * M;
        let imageCount = 0;
        for (const [b, cnt] of residue) imageCount += cnt * (residue.get(mod(2 * b - offset, d.e)) || 0);
        must(offset % q === 0 && BigInt(imageCount) ** 2n <= 2n * BigInt(eSum) ** 2n, "left-copy energy");
        totals.copyEnergies++;
      }
    }
    const image = new Set(), marked = [];
    for (const path of originalCapped) {
      if (path.e % q !== 0 || path.d % q !== 0) continue;
      const middle = folded.get(path.e), left = folded.get(path.d);
      const [u, x, w] = [path.u, path.x, path.w].map(z => z + middle.lift);
      const hitCopies = [-1, 0, 1].filter(j => left.copies[j + 1].has(u));
      must(hitCopies.length === 1, "unique folded left copy");
      const j = hitCopies[0];
      for (const [source, target] of [[path.u,u],[path.x,x],[path.w,w]]) {
        must(degrees.get(target) >= incidence.get(source).length, "high incidence survives");
        must(target % q === 0, "mark survives");
      }
      must(2 * x - w === u && mod(u - left.start - j * M, left.e) === 0, "folded path residue");
      const id = [path.e, path.d, u, w].join(",");
      must(!image.has(id) && path.u === u - middle.lift && path.w === w - middle.lift, "labelled injection");
      image.add(id);
      // Decoding deliberately uses only q via M, d, x', and w'.
      const decodedLeft = originals.get(path.d).sites.filter(site => mod(site, M) === mod(2*x-w, M));
      must(decodedLeft.length === 1 && decodedLeft[0] === path.u, "left row recovers original u");
      const decodedRight = decodedLeft[0] + w - (2*x-w);
      must(decodedRight === path.w, "exact original difference");
      const trueCount = truePairs.get(pair(decodedLeft[0],decodedRight));
      if (R.get(pair(u,w)) > trueCount) totals.foldedMultiplicityInflations++;
      marked.push({u, x, w, d:path.d, j, trueCount});
      if (j !== 0) totals.nonprimaryLeftHits++;
    }
    for (const B of [1, 2, 3]) {
      const fibres = new Map(), anchored = new Map();
      let loss = 0;
      for (const p of marked) {
        if (p.trueCount <= B) inc(anchored,[p.d,p.x,p.w].join(","));
        if (R.get(pair(p.u, p.w)) > B) { loss++; continue; }
        inc(fibres, [p.d, p.j, p.x, p.w].join(","));
      }
      for (const n of anchored.values()) {
        must(n <= B, "original trim controls folded fibre without left-copy label");
        totals.leftDecodedFibres++;
      }
      const recoveredCount = [...anchored.values()].reduce((a,b) => a+b,0);
      must(BigInt(recoveredCount) ** 2n <= 18n * BigInt(B * energy) ** 2n, "anchored energy");
      for (const n of fibres.values()) must(n <= B, "recovered middle fibre");
      must(BigInt(B * loss) <= BigInt(J) * BigInt(second), "capped loss");
      must(BigInt(marked.length - loss) ** 2n <= 18n * BigInt(B * energy) ** 2n, "all three copies");
      totals.discardedByThreshold[B] += loss;
      totals.survivingByThreshold[B] += marked.length - loss;
    }
    totals.qFolds++;
    totals.markedPaths += marked.length;
    totals.orderedSiteMiddlePairs += first;
    totals.collidingOrderedPairs += factorial;
  }
}

function main() {
  const totals = {scenarios:0, qFolds:0, originalCappedPaths:0, markedPaths:0, nonprimaryLeftHits:0, foldedMultiplicityInflations:0, leftDecodedFibres:0,
    orderedRowPairs:0, orderedSiteMiddlePairs:0, collidingOrderedPairs:0, copyEnergies:0,
    discardedByThreshold:{1:0,2:0,3:0}, survivingByThreshold:{1:0,2:0,3:0}};
  for (const config of [
    {X:75,L:28,H:2,J:1,variant:0}, {X:90,L:32,H:2,J:2,variant:0},
    {X:105,L:36,H:1,J:1,variant:1}, {X:120,L:32,H:2,J:1,variant:2},
    {X:150,L:42,H:1,J:1,variant:2}, {X:180,L:44,H:2,J:1,variant:1}
  ]) for (const t of [1,2]) verify(config,t,totals);
  must(totals.markedPaths && totals.collidingOrderedPairs && totals.nonprimaryLeftHits && totals.foldedMultiplicityInflations, "coverage");
  must(totals.discardedByThreshold[3] && totals.survivingByThreshold[1], "both sides of trims");
  return totals;
}
if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(main(), null, 2));
