// Replay the sharp-vertex interpolation with integer arithmetic.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const here = new URL(".", import.meta.url);
function read(name) {
  return readFileSync(new URL(name, here), "utf8");
}
const graph = JSON.parse(read("../graph-audit.json"));
const summary = JSON.parse(read("../capacity-polytope/receipt.json"));
const flatRows = new Map(JSON.parse(read("../capacity-polytope/star-flat-directions.json")));
const charts = JSON.parse(read("../capacity-polytope/star-flat-colorings.json"));
const capacities = [];
for (const chunk of summary.chunks) {
  const data = read("../capacity-polytope/" + chunk.file);
  assert.equal(createHash("sha256").update(data).digest("hex"), chunk.sha256);
  assert.equal(capacities.length, chunk.start);
  for (const line of data.trimEnd().split("\n")) {
    capacities.push(line.split(" | ")[0].split(" ").map(Number));
  }
}
assert.equal(capacities.length, 19688);
assert.equal(charts.length, 102);
const sum = a => a.reduce((s, x) => s + x, 0);
const masses = capacities.map(sum);
assert(masses.every(n => n > 0 && n <= 180));
function degree(v) {
  const d = Array(16).fill(0);
  for (const [a,b] of graph.edges) {
    d[a] += v[b];
    d[b] += v[a];
  }
  return d;
}
function dot(x,y) {
  let s = 0;
  for (let i=0; i<x.length; i++) s += x[i]*y[i];
  return s;
}
function policies(center, color) {
  const v = capacities[center], n = masses[center], cuts = [];
  for (let pivot=0; pivot<5; pivot++) {
    for (let i=0; i<5; i++) {
      for (let j=i+1; j<5; j++) {
        if (i===pivot || j===pivot) continue;
        const factor = color.map(k => k===pivot ? 1 : Number(k===i || k===j)*2);
        const h = v.map((x,k) => x*factor[k]);
        const other = v.map((x,k) => 2*x-h[k]);
        const first = degree(h), second = degree(other);
        assert.equal(sum(h), n);
        if (25*(dot(h,first)+dot(other,second))!==8*n*n) continue;
        const diff = first.map((x,k) => x-second[k]);
        const order = Array.from({length:16}, (_,k)=>k)
          .sort((a,b) => diff[a]-diff[b] || a-b);
        cuts.push({factor,first,second,order});
      }
    }
  }
  assert.equal(cuts.length, 10);
  return cuts;
}
function target(index, cuts, flat, needVectors) {
  const v = capacities[index], n = masses[index];
  let cross = 0;
  const value = [], degrees = [];
  for (const p of cuts) {
    let h;
    if (flat) {
      h = v.map((x,j) => p.factor[j]*x);
    } else {
      h = Array(16).fill(0);
      let left = n;
      for (const j of p.order) {
        h[j] = Math.min(left, 2*v[j]);
        left -= h[j];
        if (!left) break;
      }
    }
    assert.equal(sum(h), n);
    for (let j=0; j<16; j++) cross += h[j]*p.first[j]+(2*v[j]-h[j])*p.second[j];
    if (needVectors) {
      const signed = h.map((x,j) => x-v[j]);
      value.push(...signed);
      degrees.push(...degree(signed));
    }
  }
  if (needVectors) {
    value.push(...v);
    degrees.push(...degree(v).map(x=>10*x));
  }
  return {cross, value:Int16Array.from(value), degrees:Int16Array.from(degrees)};
}
function verifyCenter([center,support,...colors]) {
  const flat = new Set(flatRows.get(center));
  assert(flat.has(center));
  let supportUnion = 0;
  for (const index of flat) {
    const v=capacities[index], sums=Array(5).fill(0);
    v.forEach((x,j) => {
      if (x) {
        assert(colors[j]>=0 && colors[j]<5);
        sums[colors[j]]+=x;
        supportUnion |= 1<<j;
      }
    });
    assert(sums.every(x=>5*x===masses[index]));
  }
  assert.equal(supportUnion,support);
  for (const [a,b] of graph.edges) {
    if (support>>a&1 && support>>b&1) {
      const diff=(colors[a]-colors[b]+5)%5;
      assert(diff===1 || diff===4);
    }
  }
  const cuts = policies(center, colors), nc=masses[center];
  const targets = capacities.map((v,i) => {
    const c = target(i,cuts,flat.has(i),false).cross, n=masses[i];
    const gap = 16*nc*n-5*c;
    assert(gap>=0);
    assert.equal(gap===0,flat.has(i));
    return {i,c,n};
  }).sort((a,b) => b.c*a.n-a.c*b.n || a.i-b.i);
  const cache = new Map();
  function vectors(i) {
    if (!cache.has(i)) cache.set(i,target(i,cuts,flat.has(i),true));
    return cache.get(i);
  }
  let radius=40, count=0, failure=null;
  for (let first=0; first<targets.length; first++) {
    const u=targets[first];
    let used=0;
    for (let second=first; second<targets.length; second++) {
      const v=targets[second];
      const d=nc*u.n*v.n;
      const deficit=32*d-5*(u.c*v.n+v.c*u.n);
      // Bounded by 2/5 using the independence of every neighborhood.
      if (64*d*radius <= deficit*(1000-radius)) break;
      used++;
      const product = dot(vectors(u.i).degrees,vectors(v.i).value);
      const excess = 10*nc*product-16*d;
      const old=radius;
      while (excess*radius>deficit*(1000-radius)) --radius;
      if (radius<old) failure={u:u.i,v:v.i,diff:excess,gap:deficit,failed:radius+1};
      count++;
    }
    if (!used) break;
  }
  return {center,radius,count,features:cache.size,failure};
}
// The pruning constant requires only the thirty independent-set inequalities.
for (const v of capacities) for (let i=0; i<16; i++) {
  const d=graph.edges.reduce((s,[a,b])=>s+(a===i?v[b]:b===i?v[a]:0),0);
  assert(5*d<=2*sum(v));
}
const result=charts.map(verifyCenter);
assert.deepEqual(result,JSON.parse(read("sharp-pair-receipt.json")));
console.log(JSON.stringify({
  centers:result.length,
  pairsPerCenter:capacities.length*(capacities.length+1)/2,
  exactDots:sum(result.map(x=>x.count)),
  uniformRadiusPerThousand:Math.min(...result.map(x=>x.radius))
},null,2));
