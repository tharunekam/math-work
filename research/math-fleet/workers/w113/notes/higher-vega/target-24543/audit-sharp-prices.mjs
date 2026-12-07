import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';

// All vectors are in the registered physical site order. A doubled choice
// totals sum(capacities); divide it by twice that sum to obtain a real half.
export function endpointMinimum(weights, neighbors) {
  const total = weights.reduce((a,b) => a+b, 0);
  const sites = weights.flatMap((w,i) => w ? [i] : []);
  const size = 1 << sites.length;
  const mass = new Int32Array(size);
  const energy = new Int32Array(size);
  const local = sites.map(i => sites.reduce((mask,j,k) =>
    mask | (((neighbors[i] >> j) & 1) << k), 0));
  let best = Infinity;
  const minimizers = [];
  function collect(value,full,pivot,residual) {
    if (value < best) {
      best = value;
      minimizers.length = 0;
    }
    if (value === best) minimizers.push([full,pivot,residual]);
  }
  for (let full=0; full<size; full++) {
    if (full) {
      const first = 31-Math.clz32(full & -full);
      const rest = full & (full-1);
      mass[full] = mass[rest] + weights[sites[first]];
      energy[full] = energy[rest] + weights[sites[first]]*mass[rest & local[first]];
    }
    const residual = total-2*mass[full];
    if (residual === 0) collect(4*energy[full],full,-1,0);
    if (residual <= 0) continue;
    for (let j=0; j<sites.length; j++) {
      if ((full >> j) & 1 || residual >= 2*weights[sites[j]]) continue;
      collect(4*energy[full]+2*residual*mass[full & local[j]],full,j,residual);
    }
  }
  return {best,den:4*total*total,sites,minimizers};
}

const popcount = n => n.toString(2).replace(/0/g,'').length;
const gcd = (a,b) => b ? gcd(b,a%b) : a;
const dot = (x,y) => x.reduce((s,v,j) => s+v*y[j],0);

export function sharpData(mask,neighbors) {
  const w = neighbors.map((_,i) => (mask>>i)&1);
  const e = endpointMinimum(w,neighbors);
  assert.deepEqual([e.best,e.den,e.minimizers.length],[2,100,10]);
  const options = e.minimizers.map(([full,pivot,residual]) => {
    const y = w.map(() => 0);
    e.sites.forEach((i,j) => { y[i] = ((full>>j)&1) ? 2 : j===pivot ? residual : 0; });
    return y;
  });
  const adjOptions = options.map(y => neighbors.map(row =>
    y.reduce((s,v,i) => s+(((row>>i)&1)*v),0)));
  return {mask,options,adjOptions};
}

function forcedPairs(corners) {
  const edges = [];
  for (let i=0; i<corners.length; i++) {
    for (let j=0; j<i; j++) {
      const costs = corners[i].adjOptions.map(a => corners[j].options.map(b => dot(a,b)));
      if (Math.min(...costs.flat()) !== 4) continue;
      const map = costs.map(row => {
        const allowed = row.flatMap((v,k) => v===4 ? [k] : []);
        assert.equal(allowed.length,1);
        return allowed[0];
      });
      assert.equal(new Set(map).size,10);
      edges.push({i,j,map});
    }
  }
  return edges;
}

function componentLabels(nodes,edges) {
  const keep = new Set(nodes);
  const adj = new Map(nodes.map(i => [i,[]]));
  for (const {i,j,map} of edges) {
    if (!keep.has(i) || !keep.has(j)) continue;
    adj.get(i).push([j,map]);
    adj.get(j).push([i,Array.from({length:10},(_,k) => map.indexOf(k))]);
  }
  const labels = new Map();
  const components = [];
  for (const start of nodes) {
    if (labels.has(start)) continue;
    const q = [start];
    labels.set(start,Array.from({length:10},(_,k) => k));
    for (let h=0; h<q.length; h++) {
      const i = q[h];
      for (const [j,perm] of adj.get(i)) {
        const images = labels.get(i).map(k => perm[k]);
        if (labels.has(j)) assert.deepEqual(labels.get(j),images);
        else {
          labels.set(j,images);
          q.push(j);
        }
      }
    }
    components.push(q);
  }
  return {components,labels};
}

function sharpChart(owner,corners,edges,wanted=null) {
  const nodes = corners.flatMap((c,i) => popcount(c.mask&owner)===2 && (!wanted || wanted.has(c.mask)) ? [i] : []);
  const {components,labels} = componentLabels(nodes,edges);
  const which = new Map();
  const clusterChoices = components.map((q,k) => {
    q.forEach(i => which.set(i,k));
    const rows = [];
    for (const i of q) for (const j of q) if (i<j) {
      rows.push(labels.get(i).map((order,t) =>
        dot(corners[i].adjOptions[order],corners[j].options[labels.get(j)[t]])));
    }
    let choices = Array.from({length:10},(_,j) => j);
    for (;;) {
      const tight = rows.filter(r => Math.min(...choices.map(j => r[j]))===4);
      const next = choices.filter(j => tight.every(r => r[j]===4));
      if (next.length===choices.length) return choices;
      choices = next;
    }
  });
  let tuples = [[]];
  for (const choices of clusterChoices)
    tuples = tuples.flatMap(prefix => choices.map(k => [...prefix,k]));
  function mixed(i,j,tuple) {
    return dot(corners[i].adjOptions[labels.get(i)[tuple[which.get(i)]]],
      corners[j].options[labels.get(j)[tuple[which.get(j)]]]);
  }
  return {nodes,components,tuples,mixed};
}
function run(poly,neighbors) {
  const owners=[], masks=[];
  for (let m=0; m<(1<<neighbors.length); m++) {
    const chosen=neighbors.flatMap((_,i) => (m>>i)&1 ? [i] : []);
    if (chosen.every(i => !(m&neighbors[i])) &&
        neighbors.every((row,i) => (m>>i)&1 || (row&m))) owners.push(m);
    if (chosen.length===5 && chosen.every(i => popcount(m&neighbors[i])===2)) masks.push(m);
  }
  assert.deepEqual([poly.vertices.length,owners.length,masks.length],[512,20,62]);
  const histogram={}, equality=[];
  for (const ray of poly.vertices) {
    const e=endpointMinimum(ray,neighbors), d=gcd(e.best,e.den);
    const key=e.best/d+'/'+e.den/d;
    histogram[key]=(histogram[key]||0)+1;
    if (50*e.best===e.den) equality.push(ray.reduce((m,x,j) => m|((x>0)<<j),0));
    else assert.ok(250*e.best<=3*e.den);
  }
  assert.deepEqual(equality.sort((a,b) => a-b),masks);
  const corners=masks.map(m => sharpData(m,neighbors)), edges=forcedPairs(corners);
  assert.equal(edges.length,283);
  const duals={
  "2272": {
    "total": 1,
    "min": 1,
    "rows": [
      {
        "pair": [
          4804,
          6736
        ],
        "weight": 1
      }
    ]
  },
  "4110": {
    "total": 4,
    "min": 1,
    "rows": [
      {
        "pair": [
          6290,
          6536
        ],
        "weight": 1
      },
      {
        "pair": [
          3148,
          6728
        ],
        "weight": 1
      },
      {
        "pair": [
          460,
          4804
        ],
        "weight": 1
      },
      {
        "pair": [
          460,
          6536
        ],
        "weight": 1
      }
    ]
  },
  "4124": {
    "total": 4,
    "min": 1,
    "rows": [
      {
        "pair": [
          468,
          4804
        ],
        "weight": 1
      },
      {
        "pair": [
          6290,
          7300
        ],
        "weight": 1
      },
      {
        "pair": [
          3156,
          6736
        ],
        "weight": 1
      },
      {
        "pair": [
          468,
          6544
        ],
        "weight": 1
      }
    ]
  }
};
  const smallObstructions={"2272":[118,122,214,468,964,2106,3114,3116,3656,4804,6736],"4110":[118,122,173,460,1067,1110,2106,3116,3148,4804,5764,6290,6536,6728,6920,7298],"4124":[118,122,205,214,468,1069,1101,3156,4804,5764,6290,6544,6736,6928,7300]};
  const byMask=new Map(masks.map((m,i) => [m,i])), result={};
  for (const owner of owners) {
    const t=sharpChart(owner,corners,edges);
    assert.ok(t.tuples.length);
    if (!(owner in duals)) {
      assert.deepEqual([t.components.length,t.tuples.length],[1,2]);
      let max=0;
      for (const i of t.nodes) for (const j of t.nodes) if (i<=j)
        max=Math.max(max,t.tuples.reduce((s,p) => s+t.mixed(i,j,p),0));
      assert.equal(max,8);
      result[owner]={sharp_corners:t.nodes.length,components:1,equal_weight_seed_labels:t.tuples.map(x=>x[0]),maximum_twice_scaled_mixed_value:max};
      continue;
    }
    const dual=duals[owner];
    assert.equal(dual.rows.reduce((n,r) => n+r.weight,0),dual.total);
    let margin=Infinity;
    for (const p of t.tuples) {
      let excess=0;
      for (const r of dual.rows) {
        const [i,j]=r.pair.map(m=>byMask.get(m));
        assert.ok(t.nodes.includes(i) && t.nodes.includes(j));
        excess+=r.weight*(t.mixed(i,j,p)-4);
      }
      margin=Math.min(margin,excess);
    }
    assert.equal(margin,dual.min);
    assert.ok(margin>0);
    const small=sharpChart(owner,corners,edges,new Set(smallObstructions[owner]));
    assert.equal(small.nodes.length,smallObstructions[owner].length);
    const smallMargin=Math.min(...small.tuples.map(tuple => dual.rows.reduce((s,row) => {
      const [i,j]=row.pair.map(m=>byMask.get(m));
      assert.ok(small.nodes.includes(i)&&small.nodes.includes(j));
      return s+row.weight*(small.mixed(i,j,tuple)-4);
    },0)));
    assert.equal(smallMargin,dual.min);
    result[owner]={sharp_corners:t.nodes.length,components:t.components.length,possible_global_labels:t.tuples.length,dual,obstructing_masks:smallObstructions[owner],small_label_count:small.tuples.length};
  }
  return {mask:24543,base_vertices:512,sharp_corners:62,sharp_pair_permutations:283,corner_minima:histogram,owners:result};
}
if(fileURLToPath(import.meta.url)===process.argv[1]) {
  const A=physicalAdj(),P=weightPoly(A,24543);
  console.log(JSON.stringify(run(P,Array.from(blocks(P,A).nb)),null,2));
}
