"use strict";

function check(x, label) { if (!x) throw Error(label); }
function pop(x) { let n=0;for(;x;x&=x-1)n++;return n; }
function evalAt(basis,x) {
  return basis.reduce((s,b,i)=>s|((pop(b&x)&1)<<i),0);
}
function spaces(dim) {
  const spaces=[{set:1,basis:[]}],seen=new Set([1]);
  for(let i=0;i<spaces.length;i++){
    const {set,basis}=spaces[i];
    for(let j=1;j<1<<dim;j++) if(!(set&(1<<j))) {
      let next=set;
      for(let v=0;v<1<<dim;v++)if(set&(1<<v))next|=1<<(v^j);
      if(!seen.has(next)){seen.add(next);spaces.push({set:next,basis:basis.concat(j)});}
    }
  }
  return spaces;
}
const S=spaces(4);let independent=0,tested=0,rankDrops=0;
for(const U of S)for(const V of S){
  const a=1<<U.basis.length,b=1<<V.basis.length;
  const cells=new Uint8Array(a*b);
  for(let x=0;x<16;x++)cells[evalAt(U.basis,x)*b+evalAt(V.basis,x)]++;
  const uniform=cells.every(t=>t*a*b===16);
  check(uniform===((U.set&V.set)===1),"private evaluation independence");
  if(uniform)independent++;
  tested++;
}
for(const U of S)for(let l=1;l<16;l++)if(U.set&(1<<l)){
  const images=new Set();
  for(let x=0;x<16;x++)if(!(pop(l&x)&1))images.add(evalAt(U.basis,x));
  check(2*images.size===1<<U.basis.length,"restriction by a common private probe");
  rankDrops++;
}
const heavy=[7,11,13,14,15];
let rectangles=0,tight=0;
for(const A of heavy)for(const B of heavy)for(const C of heavy)for(const D of heavy)
 for(let p=0;p<4;p++)for(let q=0;q<4;q++){
  let h=0,first=0,second=0;
  for(let x=0;x<4;x++){
    first+=((A>>x)&1)&((B>>(x^p))&1);
    second+=((C>>x)&1)&((D>>(x^q))&1);
    for(let y=0;y<4;y++)
      h+=((A>>x)&1)&((B>>(x^p))&1)&((C>>y)&1)&((D>>(y^q))&1);
  }
  check(h===first*second,"independent simultaneous acceptance");
  const lb=(pop(A)+pop(B)-4)*(pop(C)+pop(D)-4);
  check(h>=lb&&lb>0,"two intersections above half");
  if(h===lb)tight++;
  rectangles++;
 }
const overlapping=[7,11,13,14];
check(overlapping.every(x=>pop(x)===3)&&overlapping.reduce((a,b)=>a&b)===0,
      "overlapping private probes can preclude simultaneous acceptance");

const ranges=new Uint32Array(1<<16),injective=new Uint32Array(1<<16);
const uniformPair=new Uint32Array(16*16);
let maps=0,fullRank=0;
for(let x=0;x<16;x++)for(let a=0;a<16;a++)for(let b=0;b<16;b++)for(let c=0;c<16;c++){
  let mask=0;
  for(let t=0;t<8;t++)mask|=1<<(x^((t&1)?a:0)^((t&2)?b:0)^((t&4)?c:0));
  ranges[mask]++;maps++;uniformPair[x*16+(x^a)]++;
  if(pop(mask)===8){injective[mask]++;fullRank++;}
}
check(uniformPair.every(x=>x===256),"unconditioned images at two positions");
for(let i=0;i<16;i++)for(let a=0;a<1<<16;a++)if(a&(1<<i)){
  ranges[a]+=ranges[a^(1<<i)];injective[a]+=injective[a^(1<<i)];
}
for(let a=0;a<1<<16;a++){
  const h=pop(a);
  check(ranges[a]*16**4>=h**8,"affine cube density induction");
  check(injective[a]*16**4>=h**8-7*16**7,"flat containment lower bound");
}
function oppositePairReplay() {
  const n = 8, size = 128, fiber = size / n;
  const labels = Array.from({length: n}, (_, i) => i);
  const codes = new Map();
  function permutations(i) {
    if (i < n) {
      for (let j = i; j < n; ++j) {
        [labels[i], labels[j]] = [labels[j], labels[i]];
        permutations(i + 1);
        [labels[i], labels[j]] = [labels[j], labels[i]];
      }
      return;
    }
    const syndrome = Array(size).fill(0);
    for (let x = 0; x < size; ++x) {
      for (let k = 0; k < n - 1; ++k)
        if (x & (1 << k)) syndrome[x] ^= labels[k] ^ labels[n - 1];
    }
    const masks = [];
    for (let t = 1; t < n; ++t) {
      let mask = 0;
      for (let k = 0; k < n - 1; ++k)
        if (pop(t & syndrome[1 << k]) % 2) mask += 1 << k;
      masks.push(mask);
    }
    masks.sort((a,b) => a-b);
    const key = masks.join(",");
    if (codes.has(key)) codes.get(key).multiplicity++;
    else codes.set(key, {syndrome, masks, labels: [...labels], multiplicity: 1});
  }
  permutations(0);
  check(codes.size === 30 && [...codes.values()].every(code => code.multiplicity === 1344),
    "all Q8 syndrome annihilators, counted over every labelling");
  function transform(values) {
    const out = values.slice();
    for (let step = 1; step < size; step *= 2)
      for (let block = 0; block < size; block += 2 * step)
        for (let k = block; k < block + step; ++k) {
          const a = out[k], b = out[k + step];
          out[k] = a + b;
          out[k + step] = a - b;
        }
    return out;
  }
  const hostMask = [1,2,4,8,16,32,64,0];
  let random = 0xc677c23;
  function next(max) {
    random = (Math.imul(random, 1664525) + 1013904223) >>> 0;
    return Math.floor((random / 4294967296) * max);
  }
  function graph(seed) {
    const f = Array.from({length: n}, () => Array(size).fill(0));
    if (seed === 0) return f;
    if (seed === 1) {
      for (let i = 0; i < n; ++i) for (let x = 0; x < size; ++x)
        f[i][x] = i < n - 1 ? ((x >> i) & 1) : pop(x) % 2;
      return f;
    }
    const edges = Array.from({length: n * size}, (_, index) => index);
    for (let i = edges.length - 1; i > 0; --i) {
      const j = next(i + 1);
      [edges[i], edges[j]] = [edges[j], edges[i]];
    }
    for (const id of edges) {
      const i = Math.floor(id / size), x = id % size;
      let closed = false;
      for (let j = 0; j < n; ++j) if (i !== j) {
        const y = x ^ hostMask[i] ^ hostMask[j];
        if (f[j][x] && f[j][y] && f[i][y]) closed = true;
      }
      if (!closed) f[i][x] = 1;
    }
    return f;
  }
  let repeatedChecks = 0, repeatState = 0x4fd28b1;
  function nextLabel() {
    repeatState = (Math.imul(1664525,repeatState)+1013904223)>>>0;
    return repeatState>>>29;
  }
  function repeatedLabels(f,G,mass) {
    const labelSets = [Array(n).fill(0),[0,0,0,0,1,1,1,1],[0,0,1,1,2,2,3,3],
      [0,0,0,0,1,2,3,4], [0,1,2,3,4,5,6,7]];
    for (let k=0; k<12; ++k) labelSets.push(Array.from({length:n},nextLabel));
    for (const ell of labelSets) {
      const sy = Array(size).fill(0);
      for (let x=0; x<size; ++x) for (let i=0; i<n-1; ++i)
        if (x & (1<<i)) sy[x] ^= ell[i]^ell[n-1];
      const values = [...new Set(sy)], q = values.length, len = size/q;
      const groups = [...new Set(ell)].map(c => ell.map((a,i) => a===c?i:-1).filter(i=>i>=0));
      const count = row => {
        const a = Array(n).fill(0);
        for (let x=0; x<size; ++x) a[sy[x]]+=row[x];
        return a;
      };
      const A = G.map(row=>row.map(count)), h = f.map(count);
      let same = 0;
      for (const J of groups) for (const i of J) for (const j of J) if(i!==j)
        for (const u of values) {
          check(A[i][j][u] >= 2*h[i][u]-len, "same-label overlap");
          same += (840/J.length)*q*A[i][j][u]*A[j][i][u];
        }
      for (const cut of [size/2,9*size/16,5*size/8,3*size/4]) {
        const good = ell.map((_,i)=>i).filter(i=>mass[i]>=cut);
        const represented = new Set(good.map(i=>ell[i])).size;
        let biasSum = 0;
        for (const i of good) for (const u of values) biasSum+=Math.max(0,2*h[i][u]-len);
        check(n*same >= 840*(biasSum**2-represented*n*size**2), "repeated-label class budget");
        repeatedChecks++;
      }
    }
  }

  const cases = 18;
  let checks = 0, highRectangles = 0, positiveResiduals = 0;
  for (let seed = 0; seed < cases; ++seed) {
    const f = graph(seed);
    const G = f.map((row,i) => f.map((_,j) =>
      row.map((b,x) => b * row[x ^ hostMask[i] ^ hostMask[j]])));
    const W = G.map(row => row.map(transform));
    const mass = f.map(row => row.reduce((s,b) => s+b,0));
    repeatedLabels(f,G,mass);
    const b = mass.map(m => Math.max(0, 2*m-size));
    let base = 0;
    for (let i=0; i<n; ++i) for (let j=0; j<n; ++j) if(i!==j) {
      check(G[i][j].every((entry,x) => entry * G[j][i][x] === 0), "square-free graph");
      check(W[i][j][0] >= b[i], "opposite-pair union bound");
      base += W[i][j][0] * W[j][i][0];
    }
    const bsum = b.reduce((s,v) => s+v,0);
    check(4*n*base >= 4*(n-1)*bsum**2 - n*n*size**2, "degree surplus bound");
    let randomDeviation = 0;
    for (const code of codes.values()) {
      const freq = new Set([0,...code.masks]);
      const count = row => {
        const c = Array(n).fill(0);
        for (let x=0; x<size; ++x) c[code.syndrome[x]] += row[x];
        return c;
      };
      const h = f.map(count), A = G.map(row => row.map(count));
      let covariance = 0, diffEnergy = 0, partnerVariation = 0;
      for (let i=0; i<n; ++i) for (let t=0; t<size; ++t) if (!freq.has(t)) {
        let sum = 0, squares = 0;
        for (let j=0; j<n; ++j) if (i!==j) {
          sum += W[i][j][t]; squares += W[i][j][t]**2;
        }
        partnerVariation += (n-1)*squares-sum**2;
      }
      for (let i=0; i<n; ++i) for (let j=0; j<n; ++j) if(i!==j) {
        let dot = 0, residual = 0;
        for (let t=0; t<size; ++t) if (!freq.has(t)) {
          dot += W[i][j][t]*W[j][i][t];
          diffEnergy += (W[i][j][t]-W[j][i][t])**2;
        }
        const delta = code.labels[i] ^ code.labels[j];
        for (let u=0; u<n; ++u) {
          residual += n*A[i][j][u]*A[j][i][u];
          check(A[i][j][u] >= h[i][u]+h[i][u^delta]-fiber,"fiber intersection");
          if (Math.min(h[i][u],h[j][u],h[i][u^delta],h[j][u^delta]) > fiber/2+1) {
            check(A[i][j][u] > 2 && A[j][i][u] > 2,"marked high rectangle");
            highRectangles++;
          }
        }
        check(dot === -residual,"high-frequency cross correlation");
        covariance += residual;
        checks++;
      }
      check(diffEnergy >= 4*covariance,"residual parallel-pair difference energy");
      check(16*n*size**2*partnerVariation >= Math.max(0,4*covariance-n*size**2)**2,
        "transverse-partner variation");
      randomDeviation += Math.abs(covariance-base);
      if (covariance > 0) positiveResiduals++;
    }
    check(4*35*randomDeviation <= 7*codes.size*n*(n-1)*size**2,"random labelling mean error");
  }
  check(positiveResiduals > 0 && highRectangles > 0,"nonvacuous witnesses");
  return {dimension:n,graphs:cases,labellingsPerGraph:40320,distinctAnnihilators:codes.size,
    orderedPairIdentities:checks,highRectangles,positiveResiduals,repeatedChecks};
}

const oppositePairs = oppositePairReplay();
console.log(JSON.stringify({privateSubspaces:S.length,orderedPairs:tested,independentPairs:independent,
  commonRankDrops:rankDrops,acceptanceConfigurations:rectangles,tightAcceptanceBounds:tight,
  overlappingThreeQuarterMasks:overlapping,affineMaps:maps,injectiveAffineMaps:fullRank,
  candidateImageSets:ranges.length,oppositePairs},null,2));
