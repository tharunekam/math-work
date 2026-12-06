'use strict';

const popcount = x => x === 0 ? 0 : 1 + popcount(x & (x - 1));
const has = (family, word) => (family & (1 << word)) !== 0;

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function upwardClosure(family, words) {
  let result = 0;
  for (let a = 0; a < words; a++) {
    for (let b = 0; b < words; b++) {
      if (has(family, a) && (a & b) === a) result |= 1 << b;
    }
  }
  return result;
}

function numerator(family, k, pos, den, fixed = -1) {
  let total = 0;
  for (let a = 0; a < (1 << k); a++) {
    if (!has(family, a) || (fixed >= 0 && !(a & (1 << fixed)))) continue;
    const w = popcount(a) - Number(fixed >= 0);
    total += pos ** w * (den - pos) ** (k - Number(fixed >= 0) - w);
  }
  return total;
}

function replay(k) {
  const words = 1 << k;
  const families = 1 << words;
  const up = [], intersections = [], stars = [];
  for (let t = 0; t < k; t++) {
    let family = 0;
    for (let a = 0; a < words; a++) if ((a >> t) & 1) family |= 1 << a;
    stars.push(family);
  }
  for (let i = 0; i < families; i++) {
    up.push(upwardClosure(i, words));
    const pair = new Set();
    for (let a = 0; a < words; a++) {
      for (let b = 0; b < words; b++) {
        if (has(i, a) && has(i, b)) pair.add(a & b);
      }
    }
    intersections.push(Array.from(pair));
  }

  // Build all legal four-edge bit-column patterns directly, before using any set criterion.
  let patterns = [[0, 0, 0, 0]];
  for (let t = 0; t < k; t++) {
    patterns = patterns.flatMap(tuple => Array.from({length: 15}, (_, edges) =>
      tuple.map((a, e) => a | (((edges >> e) & 1) << t))));
  }
  const legal = Array.from({length: families}, () => new Uint8Array(families));
  let compatiblePairs = 0, starTests = 0;
  for (let i = 0; i < families; i++) {
    const forbidden = [];
    const seen = new Set();
    for (const [a, b, c, d] of patterns) {
      if (has(i, a) && has(i, b)) {
        const hit = (1 << c) | (1 << d);
        if (!seen.has(hit)) { seen.add(hit); forbidden.push(hit); }
      }
    }
    for (let j = 0; j < families; j++) {
      const physical = forbidden.every(hit => (j & hit) !== hit);
      const sets = intersections[i].every(x => intersections[j].every(y => (x & y) !== 0));
      check(physical === sets, 'physical squares versus four-set test');
      if (!physical) continue;
      legal[i][j] = 1;
      compatiblePairs++;
      check(numerator(up[i], k, 3, 4) + numerator(up[j], k, 3, 4) <= 6 * 4 ** (k - 1),
        'three-edge marginal test');
      for (let t = 0; t < k; t++) {
        if (!(i & ~stars[t])) continue;
        for (const [a, b] of [[1, 2], [3, 5], [2, 3]]) {
          check(numerator(i, k, a, b, t) + 2 * numerator(j, k, a, b, t) <= 2 * b ** (k - 1),
            'three completions at a missing star');
          starTests++;
        }
      }
    }
  }
  for (let i = 0; i < families; i++) {
    for (let j = 0; j < families; j++) {
      if (legal[i][j]) check(legal[up[i]][up[j]], 'upward closure');
    }
  }

  let testedTuples = 0, equalityTuples = 0;
  const biases = [[1, 2], [3, 5], [2, 3]];
  const masses = biases.map(([a,b]) =>
    Array.from({length: families}, (_, i) => numerator(i, k, a, b)));
  function enumerate(prefix, start) {
    if (prefix.length === 4) {
      testedTuples++;
      const isSingleCopy = prefix.every(f => f === prefix[0]) && stars.includes(prefix[0]);
      if (isSingleCopy) equalityTuples++;
      for (let s = 0; s < biases.length; s++) {
        const [a,b] = biases[s];
        const sum = prefix.reduce((v, i) => v + masses[s][i], 0);
        const bound = 4 * a * b ** (k - 1);
        check(sum <= bound && ((sum === bound) === isSingleCopy), 'density and rigidity');
      }
      return;
    }
    for (let j = start; j < families; j++) {
      if (prefix.every(i => legal[i][j])) enumerate([...prefix, j], j);
    }
  }
  enumerate([], 0);
  return {
    copies: k, pairs: families ** 2, physicalColumnPatterns: patterns.length, compatiblePairs,
    conditionalStarChecks: starTests, unorderedFourDirectionTuples: testedTuples,
    equalityTuples, densityTests: testedTuples * biases.length
  };
}

function logitChecks(k) {
  const words = 1 << k;
  let increasing = 0, tests = 0;
  for (let f = 0; f < (1 << words); f++) {
    if (upwardClosure(f, words) !== f) continue;
    increasing++;
    const grid = [[1,3], [1,2], [3,5], [2,3], [5,7], [3,4], [4,5]];
    for (let j = 1; j < grid.length; j++) {
      const [a,b] = grid[j-1], [c,d] = grid[j];
      const x = BigInt(numerator(f,k,a,b)), y = BigInt(numerator(f,k,c,d));
      const totalX = BigInt(b ** k), totalY = BigInt(d ** k);
      check(x * (totalY-y) * BigInt((b-a)*c) <= y * (totalX-x) * BigInt((d-c)*a),
        'monotonic excess log odds');
      tests++;
    }
  }
  return {copies:k, increasingFamilies:increasing, neighboringBiasTests:tests};
}


function polyProduct(a, b) {
  const c = Array(a.length + b.length - 1).fill(0);
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) c[i+j] += a[i]*b[j];
  }
  return c;
}

function polyPower(a, k) {
  let c = [1];
  for (let i = 0; i < k; i++) c = polyProduct(c, a);
  return c;
}

function patternsFrom(columns, k) {
  let tests = [[0,0,0,0]];
  for (let i = 0; i < k; i++) {
    tests = tests.flatMap(pair => columns.map(col =>
      pair.map((a,j) => a | (((col >> j) & 1) << i))));
  }
  return tests;
}

function projectionMasks(k) {
  return Array.from({length: k}, (_,i) => {
    let f = 0;
    for (let x = 0; x < (1 << k); x++) if ((x >> i) & 1) f |= 1 << x;
    return f;
  });
}

function fivePatternCheck(k) {
  const words = 1 << k, projections = projectionMasks(k);
  const tuples = patternsFrom([0,7,11,13,14], k);
  const forbidden = [...new Set(tuples.map(t => t.reduce((m,x) => m | (1 << x), 0)))];
  const minimal = forbidden.filter(a => !forbidden.some(b => a !== b && (a & b) === b));
  const good = new Set(), profiles = new Set();
  let projectionsAtEquality = 0;
  for (let family = 0; family < 2 ** words; family++) {
    if (minimal.some(m => (m & family) === m)) continue;
    good.add(family);
    const layers = Array(k+1).fill(0);
    for (let j = 0; j < words; j++) if (has(family,j)) layers[popcount(j)]++;
    const deficit = polyProduct([1,2], polyPower([2,3], k-1));
    for (let j = 0; j <= k; j++) {
      const term = polyProduct(polyPower([1,2],j), polyPower([1,1],k-j));
      for (let d = 0; d <= k; d++) deficit[d] -= layers[j]*term[d];
    }
    check(deficit.every(a => a >= 0), 'five-column interval certificate');
    if (projections.includes(family)) {
      check(deficit.every(a => a === 0), 'projection polynomial');
      projectionsAtEquality++;
    } else {
      check(deficit[k] > 0, 'nonprojection strict, including limiting endpoint');
    }
  }
  let maximal = 0;
  for (const family of good) {
    let extendsFamily = false;
    const layers = Array(k+1).fill(0);
    for (let x = 0; x < words; x++) {
      if (has(family,x)) layers[popcount(x)]++;
      else if (good.has(family | (1 << x))) extendsFamily = true;
    }
    if (!extendsFamily) { maximal++; profiles.add(layers.join(',')); }
  }
  return {
    copies:k, testedTruthTables:2 ** words, physicalTuples:tuples.length,
    minimalForbiddenMasks:minimal.length, selfCompatible:good.size,
    inclusionMaximal:maximal, maximalLayerProfiles:profiles.size, projectionsAtEquality
  };
}

function compress(f, t, k) {
  for (let a = 0; a < (1 << k); a++) {
    const b = a | (1 << t);
    if ((a !== b) && has(f,a) && !has(f,b)) f ^= (1 << a) | (1 << b);
  }
  return f;
}

function compressionChecks(k, allowedSizes) {
  const words = 1 << k, families = 2 ** words;
  const cols = Array.from({length:15},(_,j)=>j).filter(x=>allowedSizes.includes(popcount(x)));
  for (let i = 0; i < 4; i++) {
    for (let x = 0; x < 16; x++) {
      check(cols.includes(x & ~(1 << i)) || cols.includes(x | (1 << i)), 'completion property');
    }
  }
  const tuples = patternsFrom(cols, k);
  const compatible = Array.from({length:families}, () => new Uint8Array(families));
  const shifted = Array.from({length:families}, (_,f) =>
    Array.from({length:k}, (_,t) => compress(f,t,k)));
  let shifts = 0, gains = 0;
  for (let f = 0; f < families; f++) {
    const obstructions = [...new Set(tuples.filter(([a,b])=>has(f,a)&&has(f,b))
      .map(([,,c,d]) => (1 << c) | (1 << d)))];
    for (let g = 0; g < families; g++) {
      if (!obstructions.some(m => (m & g) === m)) compatible[f][g] = 1;
    }
    for (const ff of shifted[f]) {
      check(5 * (numerator(ff,k,3,5)-numerator(f,k,3,5)) === numerator(ff^f,k,3,5),
        'compression gain at bias 3/5');
      gains++;
    }
  }
  for (let f = 0; f < families; f++) {
    for (let g = 0; g < families; g++) {
      if (!compatible[f][g]) continue;
      for (let t = 0; t < k; t++) {
        check(compatible[shifted[f][t]][shifted[g][t]] === 1, 'pair compression');
        shifts++;
      }
    }
  }
  return {copies:k, allowedSizes, compatiblePairShifts:shifts, gainChecks:gains};
}


// Directed proof of the five-copy interval inequality. Each split assigns one
// truth-table entry. An action that would complete a forbidden set is forced out.
function fiveCopyIntervalTree() {
  const k = 5, words = 2 ** k;
  const bits = Array.from({length:words}, (_,i) => 1n << BigInt(i));
  const byBit = new Map(bits.map((b,i) => [b,i]));
  const all = (1n << BigInt(words)) - 1n;
  const stars = Array.from({length:k}, (_,j) =>
    bits.reduce((s,b,i) => s | (((i >> j) & 1) ? b : 0n), 0n));
  const tuples = patternsFrom([0,7,11,13,14], k);
  const raw = [...new Set(tuples.map(t => t.reduce((m,x) => m | bits[x], 0n)))];
  const minimal = raw.filter(a => !raw.some(b => a !== b && (a & b) === b));
  const hyperedges = minimal.filter(m => m !== 1n);
  check(minimal.includes(1n), 'empty word is forced out');
  const weights = bits.map((_,i) => polyProduct(polyPower([1,2],popcount(i)),
    polyPower([1,1], k-popcount(i))));
  const bound = polyProduct([1,2], polyPower([2,3], k-1));
  let nodes = 0, rejected = 0, starBounds = 0, polynomialBounds = 0, splits = 0;
  function verify(yes,no) {
    nodes++;
    let forced = 0n;
    for (const e of hyperedges) {
      if (e & no) continue;
      const r = e & ~yes;
      if (!r) { rejected++; return; }
      if (!(r & (r-1n))) forced |= r;
    }
    no |= forced;
    const alive = all ^ no;
    if (stars.some(s => (s & alive) === alive)) { starBounds++; return; }
    let upper = Array(k+1).fill(0);
    for (let u = alive; u; u &= u-1n) {
      const w = weights[byBit.get(u & -u)];
      for (let d = 0; d <= k; d++) upper[d] += w[d];
    }
    if (upper.every((v,i) => v <= bound[i]) && upper[k] < bound[k]) {
      polynomialBounds++; return;
    }
    const scores = Array(words).fill(0);
    for (const e of hyperedges) {
      if (e & no) continue;
      const r = e & ~yes;
      let size = 0;
      for (let u = r; u; u &= u-1n) size++;
      for (let u = r; u; u &= u-1n) {
        scores[byBit.get(u & -u)] += size === 2 ? 8 : size === 3 ? 3 : 1;
      }
    }
    let best = 0;
    for (let i = 1; i < words; i++) if (scores[i] > scores[best]) best = i;
    check(scores[best] > 0 && !(bits[best] & (yes|no)), 'unresolved leaf or nonfresh split');
    splits++;
    verify(yes | bits[best], no);
    verify(yes, no | bits[best]);
  }
  verify(0n,1n);
  check(nodes === 2*splits + 1 && splits+1 === starBounds+polynomialBounds+rejected,
    'exhaustive binary tree');
  return {copies:k, physicalTuples:tuples.length, minimalForbiddenMasks:minimal.length,
    nodes, splits, rejected, starBounds, polynomialBounds};
}


// Exact integer comparisons for the biased triangle inequality (8).
function triangleSpectral(k) {
  const words=1 << k;
  let familiesTested=0, triangleFree=0, estimates=0, endpointStars=0;
  let duplicationColumns=0;
  for(let x=0;x<words;x++)for(let y=0;y<words;y++){
    const z=x^y;
    for(let w=0;w<16;w++)if(popcount(w)===2){
      for(let t=0;t<k;t++){
        const sides=Array.from({length:4},(_,s)=>s);
        const one=sides.filter(s=>w>>s&1), zero=sides.filter(s=>!(w>>s&1));
        const col=((x>>t)&1)*((1<<zero[0])+(1<<zero[1]))
          +((y>>t)&1)*(1<<one[0])+((z>>t)&1)*(1<<one[1]);
        check(col===0 || col===w || popcount(col)===3,'duplicate triangle readback');
        duplicationColumns++;
      }
    }
  }
  for(const [a,b] of [[1,2],[3,5],[2,3]]){
    const B=b**k,T=(2*b)**k, l=b-2*a, d=2*(b-a), ab=a*(b-a);
    const w=Array.from({length:words},(_,x)=>a**popcount(x)*(b-a)**(k-popcount(x)));
    const pair=w.map((_,x)=>w.map((__,y)=>{
      const occ=popcount(x|y);return a**occ*(2*b-3*a)**(k-occ);
    }));
    for(let F=0;F<(1<<words);F++){
      let u=0, tri=0;
      const single=Array(k).fill(0);
      let hasTriangle=false;
      for(let x=0;x<words;x++)if(has(F,x)){
        u+=w[x];
        for(let t=0;t<k;t++)single[t]+=w[x]*(b*((x>>t)&1)-a);
        for(let y=0;y<words;y++)if(has(F,y)&&has(F,x^y)){
          hasTriangle=true;
          tri+=pair[x][y];
        }
      }
      const H=ab*(u*B-u*u)-single.reduce((s,z)=>s+z*z,0);
      check(H>=0,'nonnegative exact higher Fourier mass');
      const first=2n*BigInt(d-l)*BigInt(d*d)*BigInt(ab)*BigInt(u)*BigInt(b*u-a*B)*BigInt(T);
      const second=2n*BigInt(l**3-l*d*d)*BigInt(b)*BigInt(H)*BigInt(T);
      const right=BigInt(tri)*BigInt(b)*BigInt(d**3)*BigInt(ab)*BigInt(B)**2n;
      check(first+second<=right,'exact triangle energy');
      if(!hasTriangle){
        check(b*u<=a*B,'triangle-free price');
        if(2*a>b && b*u===a*B){
          const projection=Array.from({length:k},(_,t)=>t).some(t=>
            Array.from({length:words},(_,x)=>x).every(x=>has(F,x)===!!(x>>t&1)));
          check(projection,'all equality cases are positive coordinate functions');
          endpointStars++;
        }
        if(b===2)triangleFree++;
      }
      familiesTested+=+(b===2);
      estimates++;
    }
  }
  return {copies:k,familiesTested,triangleFree,estimates,endpointStars,duplicationColumns};
}
// A local empty bottom propagates through a 0/3 three-cube.
function emptyZeroThreePrism() {
  const edge=(x,i)=>i*4+(x&((1<<i)-1))+((x>>(i+1))<<i);
  let legal=0;
  for(let h=0;h<4096;h++){
    const totals=[];
    for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let b=0;b<2;b++){
      const x=b<<(3-i-j);
      const ids=[edge(x,i),edge(x,j),edge(x^(1<<i),j),edge(x^(1<<j),i)];
      totals.push(ids.reduce((s,e)=>s+((h>>e)&1),0));
    }
    if(totals.every(v=>v===0||v===3)&&totals.includes(0)){
      check(h===0,'empty 0/3 prism propagation');legal++;
    }
  }
  return {assignments:4096,zeroThreeWithEmpty:legal};
}

const receipt = {
  format: 'copy-aggregation-price-v1',
  pairAndFourDirectionTests: [1,2,3].map(replay),
  oddsTests: [1,2,3,4].map(logitChecks),
  triangleSpectral: [1,2,3,4].map(triangleSpectral),
  emptyZeroThreePrism: emptyZeroThreePrism(),
  fiveCopyIntervalTree: fiveCopyIntervalTree(),
  fivePatternTests: [1,2,3,4].map(fivePatternCheck),
  pairCompressionTests: [1,2,3].flatMap(k => [[0,1,3],[0,2,3]].map(s => compressionChecks(k,s)))
};
console.log(JSON.stringify(receipt, null, 2));
