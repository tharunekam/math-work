'use strict';
const {feasible} = require('./strict-gap-cone.cjs');

function convexLengthCones(n, rankCount, matched = false, extraGapRows = {}) {
  const V = Array.from({length: n}, (_, i) => i);
  const edge = V.map(() => Array(n).fill(-1));
  let serial = 0;
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) edge[i][j] = edge[j][i] = serial++;
  }
  const ordinary = [], squared = [], polygons = [], subsets = [];
  function add(forms, edges, strict = true) {
    const terms = new Map();
    for (const [i, j, coefficient] of edges) {
      const id = edge[i][j];
      terms.set(id, (terms.get(id) || 0) + coefficient);
    }
    forms.push({terms: [...terms].filter(([, c]) => c), strict});
  }
  function negativeType(points, weights) {
    const edges = [];
    let signChanges = 0;
    for (let i = 0; i < points.length; i++) {
      if (Math.sign(weights[i]) !== Math.sign(weights[(i + 1) % points.length])) signChanges++;
      for (let j = i + 1; j < points.length; j++) edges.push([points[i], points[j], -weights[i]*weights[j]]);
    }
    // Two contiguous sign blocks have disjoint convex hulls and give strict
    // positivity even for squared distances.
    add(squared, edges, signChanges === 2);
    add(ordinary, edges);
  }
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
    for (let c = b + 1; c < n; c++) {
      const tri = [a,b,c];
      for (let k = 0; k < 3; k++) {
        const i = tri[k], j = tri[(k+1)%3], h = tri[(k+2)%3];
        add(ordinary, [[i,j,1],[i,h,1],[j,h,-1]]);
        const weights = [1,1,1];
        weights[k] = -2;
        negativeType(tri, weights);
      }
      for (let d = c + 1; d < n; d++) {
        add(ordinary, [[a,c,1],[b,d,1],[a,b,-1],[c,d,-1]]);
        add(ordinary, [[a,c,1],[b,d,1],[a,d,-1],[b,c,-1]]);
        const quad = [a,b,c,d];
        for (const w of [[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]) negativeType(quad,w);
        for (let k = 0; k < 4; k++) {
          const weights = [1,1,1,1];
          weights[k] = -3;
          negativeType(quad, weights);
        }
      }
    }
  }
  if (matched) {
    if (n % 2 !== 0) throw Error('even opposite matching required');
    const h = n / 2, opposite = i => (i+h)%n;
    const dot = (i,j,c) => [[opposite(i),j,c],[i,opposite(j),c],[i,j,-c],[opposite(i),opposite(j),-c]];
    for (let i = 0; i < n; i++) for (let u = 1; u < h; u++) {
      for (let v = u + 1; v < h; v++) add(squared,[...dot(i,(i+u)%n,1),...dot(i,(i+v)%n,-1)]);
    }
    for (let mask = 0; mask < 1 << n; mask++) {
      const sites = V.filter(i => (mask >> i) & 1);
      if (sites.length < 4) continue;
      polygons.push(sites.map((i,k) => edge[i][sites[(k+1)%sites.length]]));
      const pairs = [];
      for (let i = 0; i < sites.length; i++) for (let j = i+1; j < sites.length; j++) {
        pairs.push(edge[sites[i]][sites[j]]);
      }
      subsets.push({size:sites.length,pairs});
    }
  }
  function constraints(forms, domains) {
    const low = domains.map(m => 32-Math.clz32(m & -m));
    const high = domains.map(m => 32-Math.clz32(m));
    const seen = new Map();
    for (const {terms, strict} of forms) {
      const gaps = Array(rankCount).fill(0);
      for (const [id,c] of terms) {
        const optimistic = c > 0 ? high[id] : low[id];
        for (let j = 0; j < optimistic; j++) gaps[j] += c;
      }
      if (gaps.every(x => x>=0) && gaps.some(x => x>0)) continue;
      const key = gaps.join(',');
      if (!seen.has(key)) seen.set(key,{a:gaps,strict});
      else if (strict) seen.get(key).strict = true;
    }
    return [...seen.values()];
  }
  function perimeter(domains, useSquared) {
    const rows = [], seen = new Set();
    const low = domains.map(m => 32-Math.clz32(m & -m));
    // Every k-gon having all boundary edges at least d_j gives 7 k d_j < 22 D.
    const largest = Array(rankCount).fill(0);
    for (const boundary of polygons) {
      const minimum = Math.min(...boundary.map(e => low[e]));
      for (let j = 0; j < minimum; j++) largest[j] = Math.max(largest[j],boundary.length);
    }
    if (useSquared) for (let k = 0; k < rankCount; k++) {
      const coefficient = 49 * largest[k] ** 2;
      if (coefficient <= 484) continue;
      const a = Array(rankCount).fill(484);
      for (let j = 0; j <= k; j++) a[j] -= coefficient;
      rows.push({a,strict:true});
    }
    for (const boundary of polygons) {
      const a = Array(rankCount).fill(useSquared ? 484 : 22);
      for (const e of boundary) {
        const k = low[e], c = useSquared ? Math.max(154,49*largest[k-1]) : 7;
        for (let j = 0; j < k; j++) a[j] -= c;
      }
      if (a.every(x => x>=0) && a.some(x => x>0)) continue;
      const key = a.join(',');
      if (!seen.has(key)) { seen.add(key); rows.push({a,strict:true}); }
    }
    return rows;
  }
  function jung(domains) {
    const low = domains.map(m => 32-Math.clz32(m & -m));
    const high = domains.map(m => 32-Math.clz32(m));
    const seen = new Map();
    for (const {size,pairs} of subsets) {
      const top = Math.max(...pairs.map(e => high[e]));
      const a = Array(rankCount).fill(0);
      for (let j=0; j<top; j++) a[j] = size*size;
      for (const e of pairs) for (let j=0; j<low[e]; j++) a[j] -= 3;
      if (a.every(x => x>=0) && a.some(x => x>0)) continue;
      const key = a.join(',');
      if (!seen.has(key)) seen.set(key,{a,strict:true});
    }
    return [...seen.values()];
  }
  const witnesses = new Map([[ordinary,[]],[squared,[]]]);
  function satisfies(rows, gaps) {
    return rows.every(({a,strict}) => {
      let value = 0;
      for (let i = 0; i < rankCount; i++) value += a[i] * gaps[i];
      return strict ? value > 0 : value >= 0;
    });
  }
  function run(domains, budget = 100, includeCertificate = false) {
    const systems = [
      [ordinary, 'convex-length-cone', extraGapRows.ordinary || []],
      [squared, 'squared-negative-type-cone', extraGapRows.squared || []]
    ];
    for (const [forms,label,extraRows] of systems) {
      const rows = constraints(forms,domains);
      rows.push(...extraRows);
      if (matched) rows.push(...perimeter(domains,forms===squared));
      if (matched && forms === squared) rows.push(...jung(domains));
      const cache = witnesses.get(forms);
      if (cache.some(gaps => satisfies(rows,gaps))) continue;
      const r = feasible(rows,rankCount,budget);
      if (r.feasible === false) {
        const f = {ok:false,rule:label,pivots:r.pivots,rows:rows.length};
        if (includeCertificate) f.certificate = r.certificate;
        return f;
      }
      if (r.feasible === true) {
        const gaps = r.witness.map(Number), max = 484+Math.max(154*n,49*n*n);
        if (gaps.every(Number.isSafeInteger) && Math.max(...gaps)*rankCount*max < Number.MAX_SAFE_INTEGER) {
          if (!satisfies(rows,gaps)) throw Error('incorrect feasible cone witness');
          cache.unshift(gaps);
          if (cache.length>12) cache.pop();
        }
      }
    }
    return {ok:true};
  }
  return {run,constraints,ordinary,squared};
}
module.exports = {convexLengthCones};
if (require.main === module) {
  const word=process.argv[2];
  if (!word || !/^[1-8]{45}$/.test(word)) throw Error('supply 45 upper-triangular ranks in 1..8');
  const d=Array.from(word,c=>1<<(Number(c)-1));
  console.log(JSON.stringify(convexLengthCones(10,8,true).run(d,500,true)));
}
