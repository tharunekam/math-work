import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {
  homogeneousTwo,
  homogeneousFixedThird
} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";
import {runBound28Audit} from "./bound28.mjs";

const target = 347;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

function primitiveCapacity(order) {
  let best = {type: "empty", order, cells: 0};
  for (const prime of [5, 7, 11]) {
    const layerLimit = (prime + 1) / 2;
    for (let labels = 1; labels <= prime * prime; labels++) {
      const extra = order - 2 * labels;
      if (extra < 0) break;
      for (let full = 0; full <= layerLimit && 2 * prime * full <= extra; full++) {
        const partial = full < layerLimit ?
          Math.min(extra - 2 * prime * full, 2 * prime - 1) : 0;
        const extraCells = Math.min(labels, Math.floor(partial * partial / 4));
        const cells = labels * full + extraCells;
        if (cells > best.cells) {
          best = {type: "field", order, cells, prime, labels, full, partial};
        }
      }
    }
  }

  // A single rational rectangular layer is also a matching component.
  for (let left = 1; 2 * left * left + 2 * left <= order; left++) {
    const right = Math.floor((order - left) / (2 * left + 1));
    if (right < left) continue;
    const cells = left * right;
    if (cells > best.cells) {
      best = {type: "rational", order, cells, left, right};
    }
  }
  return best;
}

function capacityModel() {
  const base = 254;
  const lastOrder = 2 * base - 1;
  const cutoff = 252 * 251 / 2;
  const single = Array.from({length: lastOrder + 1}, (_, order) => primitiveCapacity(order));
  const capacity = single.map((component, order) => {
    let best = {cells: component.cells, parts: [order]};
    for (let first = 1; first <= Math.floor(order / 2); first++) {
      const cells = single[first].cells + single[order - first].cells;
      if (cells > best.cells) best = {cells, parts: [first, order - first]};
    }
    return best;
  });

  assert.equal(capacity[253].cells, 378);
  assert.ok(2 * capacity[253].cells >= 3 * 253 - 6);
  let minimumExcess = Infinity;
  for (let order = base; order <= lastOrder; order++) {
    const excess = 2 * capacity[order].cells - 3 * order;
    assert.ok(excess >= 0);
    minimumExcess = Math.min(minimumExcess, excess);
  }
  assert.equal(minimumExcess, 3);

  const attained = new Uint8Array(cutoff + 1);
  for (let order = 0; order <= 256; order++) {
    for (let cells = 0; cells <= capacity[order].cells; cells++) {
      const total = order * (order - 1) / 2 - 2 * cells;
      if (total >= 0 && total <= cutoff) attained[total] = 1;
    }
  }
  const missing = [];
  for (let total = 347; total <= cutoff; total++) {
    if (!attained[total]) missing.push(total);
  }
  assert.equal(missing.length, 4501);
  assert.equal(missing.at(-1), 29894);
  return {base, lastOrder, cutoff, single, capacity, minimumExcess, missing};
}

function fieldCoordinates(prime) {
  const mod = value => ((value % prime) + prime) % prime;
  const points = Array.from(
    {length: prime * prime},
    (_, index) => [index % prime, Math.floor(index / prime)]
  );
  const directions = Array.from({length: prime}, (_, slope) => [1, slope]);
  directions.push([0, 1]);
  const layers = [];
  const used = new Set();

  for (let first = 0; first <= prime; first += 2) {
    const second = first + 1;
    assert.ok(!used.has(first) && !used.has(second));
    used.add(first);
    used.add(second);
    const [a, b] = directions[first];
    const [c, d] = directions[second];
    const determinant = mod(a * d - b * c);
    let inverse = 1;
    while (inverse < prime && mod(inverse * determinant) !== 1) inverse++;
    assert.ok(inverse < prime);
    const positions = points.map(([x, y]) => [
      mod(inverse * (d * x - c * y)),
      mod(inverse * (a * y - b * x))
    ]);
    assert.equal(new Set(positions.map(point => point.join(","))).size, prime * prime);
    layers.push(positions);
  }
  return layers;
}

function auditPrimitive(component, fields) {
  if (component.type === "empty") {
    assert.equal(component.cells, 0);
    return {cells: 0, edges: 0, anchors: 0};
  }

  let selected;
  let positions;
  let layerSizes;
  if (component.type === "field") {
    const {prime, labels, full, partial} = component;
    positions = fields.get(prime);
    const left = Math.floor(partial / 2);
    const right = partial - left;
    const inside = [];
    const outside = [];
    for (let label = 0; label < prime * prime; label++) {
      if (partial > 0 &&
          positions[full][label][0] < left &&
          positions[full][label][1] < right) {
        inside.push(label);
      } else {
        outside.push(label);
      }
    }
    selected = inside.slice(0, labels);
    selected.push(...outside.slice(0, labels - selected.length));
    assert.equal(selected.length, labels);
    assert.equal(new Set(selected).size, labels);
    layerSizes = Array.from({length: full}, () => [prime, prime]);
    if (partial > 0) layerSizes.push([left, right]);
  } else {
    const {left, right} = component;
    selected = Array.from({length: left * right}, (_, index) => index);
    positions = [selected.map(index => [index % left, Math.floor(index / left)])];
    layerSizes = [[left, right]];
  }

  const usedEdges = new Set();
  let anchors = 2 * selected.length;
  let cells = 0;
  for (let layer = 0; layer < layerSizes.length; layer++) {
    const [left, right] = layerSizes[layer];
    for (let index = 0; index < selected.length; index++) {
      const [x, y] = positions[layer][selected[index]];
      if (x >= left || y >= right) continue;
      const a0 = 2 * index;
      const a1 = a0 + 1;
      const b = anchors + x;
      const c = anchors + left + y;
      for (const [u, v] of [[a0, b], [a1, c], [a0, c], [a1, b]]) {
        assert.notEqual(u, v);
        const key = Math.min(u, v) + "," + Math.max(u, v);
        assert.ok(!usedEdges.has(key));
        usedEdges.add(key);
      }
      cells++;
    }
    anchors += left + right;
  }
  assert.equal(cells, component.cells);
  assert.equal(usedEdges.size, 4 * cells);
  assert.ok(anchors <= component.order);
  return {cells, edges: usedEdges.size, anchors};
}

function auditCapacity(model) {
  const fields = new Map([5, 7, 11].map(prime => [prime, fieldCoordinates(prime)]));
  const descriptors = new Map();
  for (const component of model.single) {
    const {order, cells, ...geometry} = component;
    const key = JSON.stringify(geometry);
    if (!descriptors.has(key)) descriptors.set(key, component);
  }
  let cells = 0;
  let edges = 0;
  let largestPrimitive = 0;
  for (const component of descriptors.values()) {
    const replay = auditPrimitive(component, fields);
    cells += replay.cells;
    edges += replay.edges;
    largestPrimitive = Math.max(largestPrimitive, replay.anchors);
  }
  for (let order = 0; order < model.capacity.length; order++) {
    const entry = model.capacity[order];
    assert.equal(entry.parts.reduce((sum, part) => sum + part, 0), order);
    assert.equal(
      entry.parts.reduce((sum, part) => sum + model.single[part].cells, 0),
      entry.cells
    );
    assert.ok(entry.parts.length <= 2);
  }
  return {primitiveGeometries: descriptors.size, cells, edges, largestPrimitive};
}

const f9Matching = [[0,1],[2,3],[4,6],[5,7],[8,9]];

function f9Add(x, y) {
  return (x % 3 + y % 3) % 3 +
    3 * ((Math.floor(x / 3) + Math.floor(y / 3)) % 3);
}

function f9Neg(x) {
  return (3 - x % 3) % 3 + 3 * ((3 - Math.floor(x / 3)) % 3);
}

function f9Sub(x, y) {
  return f9Add(x, f9Neg(y));
}

function f9Mul(x, y) {
  const a = x % 3;
  const b = Math.floor(x / 3);
  const c = y % 3;
  const d = Math.floor(y / 3);
  return ((a * c - b * d) % 3 + 3) % 3 + 3 * ((a * d + b * c) % 3);
}

function f9Inv(x) {
  for (let y = 1; y < 9; y++) {
    if (f9Mul(x, y) === 1) return y;
  }
  throw new Error("Zero has no inverse in F9");
}

function f9Det(u, v) {
  return f9Sub(f9Mul(u[0], v[1]), f9Mul(u[1], v[0]));
}

function f9Geometry() {
  const directions = Array.from({length: 9}, (_, slope) => [1, slope]);
  directions.push([0, 1]);
  const points = Array.from({length: 81}, (_, index) => [index % 9, Math.floor(index / 9)]);
  const coordinates = f9Matching.map(([first, second]) => {
    const [a, b] = directions[first];
    const [c, d] = directions[second];
    const inverse = f9Inv(f9Sub(f9Mul(a, d), f9Mul(b, c)));
    const result = points.map(([x, y]) => [
      f9Mul(inverse, f9Sub(f9Mul(d, x), f9Mul(c, y))),
      f9Mul(inverse, f9Sub(f9Mul(a, y), f9Mul(b, x)))
    ]);
    assert.equal(new Set(result.map(point => point.join(","))).size, 81);
    return result;
  });
  return {directions, points, coordinates};
}

function f9FieldAudit() {
  let triples = 0;
  for (let a = 0; a < 9; a++) {
    assert.equal(f9Add(a, 0), a);
    assert.equal(f9Add(a, f9Neg(a)), 0);
    assert.equal(f9Mul(a, 1), a);
    assert.equal(f9Mul(a, 0), 0);
    if (a !== 0) assert.equal(f9Mul(a, f9Inv(a)), 1);
    for (let b = 0; b < 9; b++) {
      assert.equal(f9Add(a, b), f9Add(b, a));
      assert.equal(f9Mul(a, b), f9Mul(b, a));
      for (let c = 0; c < 9; c++) {
        assert.equal(f9Add(f9Add(a, b), c), f9Add(a, f9Add(b, c)));
        assert.equal(f9Mul(f9Mul(a, b), c), f9Mul(a, f9Mul(b, c)));
        assert.equal(f9Mul(a, f9Add(b, c)), f9Add(f9Mul(a, b), f9Mul(a, c)));
        triples++;
      }
    }
  }
  return {elements: 9,checkedTriples: triples};
}

function f9SublineAudit(geometry) {
  const {directions} = geometry;
  function crossRatio(a, b, c, d) {
    const numerator = f9Mul(f9Det(directions[c], directions[a]), f9Det(directions[d], directions[b]));
    const denominator = f9Mul(f9Det(directions[c], directions[b]), f9Det(directions[d], directions[a]));
    return f9Mul(numerator, f9Inv(denominator));
  }

  const sublines = [];
  for (let a = 0; a < 10; a++) {
    for (let b = a + 1; b < 10; b++) {
      for (let c = b + 1; c < 10; c++) {
        for (let d = c + 1; d < 10; d++) {
          if (crossRatio(a,b,c,d) === 2) sublines.push([a,b,c,d]);
        }
      }
    }
  }
  assert.equal(sublines.length, 30);
  const edgePairs = [];
  for (let first = 0; first < f9Matching.length; first++) {
    for (let second = first + 1; second < f9Matching.length; second++) {
      const [a,b,c,d] = [...f9Matching[first], ...f9Matching[second]];
      const value = crossRatio(a,b,c,d);
      assert.notEqual(value, 2);
      edgePairs.push({first,second,crossRatio:value});
    }
  }
  return {sublineCount:sublines.length,edgePairs};
}

function f9EightPointAudit(geometry) {
  const {directions,coordinates} = geometry;
  let nearSquareConfigurations = 0;
  let rectangleConfigurations = 0;
  let comparisons = 0;
  let minimumOtherCost = Infinity;

  function physicalPoints(first, second, xs, ys) {
    const u = directions[first];
    const v = directions[second];
    const result = [];
    for (const x of xs) {
      for (const y of ys) {
        result.push([
          f9Add(f9Mul(x,u[0]),f9Mul(y,v[0])),
          f9Add(f9Mul(x,u[1]),f9Mul(y,v[1]))
        ]);
      }
    }
    return result;
  }

  function check(points, originalLayer) {
    assert.equal(points.length, 8);
    assert.equal(new Set(points.map(point => point.join(","))).size, 8);
    for (let layer = 0; layer < f9Matching.length; layer++) {
      if (layer === originalLayer) continue;
      const positions = points.map(([x,y]) => coordinates[layer][x+9*y]);
      const cost = new Set(positions.map(([x]) => x)).size +
        new Set(positions.map(([,y]) => y)).size;
      assert.ok(cost > 6);
      minimumOtherCost = Math.min(minimumOtherCost,cost);
      comparisons++;
    }
  }

  for (let layer = 0; layer < f9Matching.length; layer++) {
    const [first,second] = f9Matching[layer];
    for (let a = 2; a < 9; a++) {
      for (let b = 1; b < 9; b++) {
        for (let c = b + 1; c < 9; c++) {
          const points = physicalPoints(first,second,[0,1,a],[0,b,c]);
          for (let omitted = 0; omitted < 9; omitted++) {
            check(points.filter((_,index) => index !== omitted),layer);
            nearSquareConfigurations++;
          }
        }
      }
    }

    for (const [u,v] of [[first,second],[second,first]]) {
      for (let a = 1; a < 9; a++) {
        for (let b = a + 1; b < 9; b++) {
          for (let c = b + 1; c < 9; c++) {
            check(physicalPoints(u,v,[0,1],[0,a,b,c]),layer);
            rectangleConfigurations++;
          }
        }
      }
    }
  }
  assert.equal(nearSquareConfigurations,8820);
  assert.equal(rectangleConfigurations,560);
  return {nearSquareConfigurations,rectangleConfigurations,comparisons,minimumOtherCost};
}

function f9Witness(total, order, labels, retained, geometry) {
  const usedAnchors = 2 * labels + 90;
  assert.ok(usedAnchors <= order && labels <= 81 && retained <= 5 * labels);
  const cells = [];
  for (let layer = 0; layer < f9Matching.length; layer++) {
    for (let label = 0; label < labels; label++) {
      const [x,y] = geometry.coordinates[layer][label];
      cells.push([2*label,2*label+1,2*labels+18*layer+x,2*labels+18*layer+9+y]);
    }
  }
  cells.length = retained;
  const colors = new Int32Array(order * order);
  colors.fill(-1);
  let nextColor = 0;

  function paint(u,v,color) {
    assert.notEqual(u,v);
    assert.equal(colors[u*order+v],-1);
    colors[u*order+v] = color;
    colors[v*order+u] = color;
  }

  for (const [a0,a1,b,c] of cells) {
    paint(a0,b,nextColor);
    paint(a1,c,nextColor);
    nextColor++;
    paint(a0,c,nextColor);
    paint(a1,b,nextColor);
    nextColor++;
  }
  for (let u = 0; u < order; u++) {
    for (let v = u + 1; v < order; v++) {
      if (colors[u*order+v] < 0) paint(u,v,nextColor++);
    }
  }

  const counts = new Uint32Array(nextColor);
  const endpoints = Array.from({length: nextColor},() => []);
  for (let u = 0; u < order; u++) {
    for (let v = u + 1; v < order; v++) {
      const color = colors[u*order+v];
      counts[color]++;
      endpoints[color].push(u,v);
    }
  }
  let pairedColors = 0;
  for (let color = 0; color < nextColor; color++) {
    assert.ok(counts[color] === 1 || counts[color] === 2);
    if (counts[color] === 2) {
      pairedColors++;
      assert.equal(new Set(endpoints[color]).size,4);
    }
  }
  assert.equal(pairedColors,2*retained);
  assert.equal(nextColor,order*(order-1)/2-2*retained);
  assert.equal(nextColor+1,total);
  return {
    target:347,total,order,labels,availableCells:5*labels,retainedCells:retained,
    usedAnchors,paddingAnchors:order-usedAnchors,internalColors:nextColor,
    baselineColors:1,finiteEdges:order*(order-1)/2,pairedColors,
    cellsSha256:digest(cells)
  };
}

function verifyF9() {
  const field = f9FieldAudit();
  const geometry = f9Geometry();
  const sublines = f9SublineAudit(geometry);
  const critical = f9EightPointAudit(geometry);
  const witnesses = [
    f9Witness(21368,210,58,289,geometry),
    f9Witness(24357,224,62,310,geometry)
  ];
  return {field,matching:f9Matching,sublines,critical,witnesses};
}

// Explicit exceptional homogeneous witnesses, with columns:
// total colors, first class size, second class size, third class size, ternary modes.
// The full graph and every class-prefix palette are checked by verifyGraph.
const exceptionalThree = [
  [1322,14,50,1,3209],
  [1754,53,7,1,1742],
  [1766,11,134,1,19015],
  [2274,250,7,1,6126],
  [2693,8,66,1,6127],
  [2804,14,75,1,4398],
  [2846,30,87,1,19015],
  [2963,18,77,1,4398],
  [2999,332,5,3,6306],
  [3464,11,83,1,3209],
  [3470,77,7,1,1742],
  [3607,18,85,1,4398],
  [3647,8,78,1,6127],
  [3778,18,87,1,4398],
  [3788,11,268,2,19338],
  [3967,10,89,1,3209],
  [3989,83,7,1,1742],
  [4178,8,84,1,6127],
  [4311,8,93,1,1022],
  [4315,18,93,1,4398],
  [4363,8,86,1,6127],
  [4492,7,95,1,3209],
  [4502,18,95,1,4398],
  [4538,18,225,1,19257],
  [4685,14,97,1,4398],
  [4703,14,274,2,19338],
  [4723,33,133,1,19015],
  [4749,12,314,2,19338],
  [4886,17,99,1,4398],
  [4904,20,221,1,19257],
  [4916,43,104,2,19096],
  [4924,12,88,2,6127],
  [5079,14,101,1,4398],
  [5087,18,101,1,4398],
  [5091,9,101,1,1022],
  [5298,14,90,1,12688],
  [5306,10,103,2,3533],
  [5316,11,103,2,3533],
  [5318,12,92,1,6127],
  [5493,8,105,1,1022],
  [5507,14,92,1,12688],
  [5515,17,104,1,11957],
  [5557,14,105,1,3209],
  [5708,18,107,1,4398],
  [5718,38,141,1,19015],
  [5722,10,107,1,3209],
  [5732,11,107,1,3209],
  [5744,32,167,1,19015],
  [5748,44,123,1,19015],
  [5756,64,83,2,19096],
  [5927,9,109,1,1022],
  [5931,8,107,1,18305],
  [5939,10,109,2,3533],
  [5949,11,109,2,3533],
  [6134,14,111,1,4398],
  [6146,9,111,1,1022],
  [6152,32,179,1,19257],
  [6190,34,170,1,19015],
  [6383,14,100,1,12688],
  [6411,51,119,1,19015],
  [6415,67,91,1,19015],
  [6582,7,115,1,3209],
  [6590,17,115,1,4398],
  [6598,20,115,1,11202],
  [6606,10,115,1,3209],
  [6610,36,172,1,19015],
  [6632,12,104,1,6127],
  [6819,8,117,1,1022],
  [6823,18,117,1,4398],
  [6827,9,117,1,1022],
  [6857,107,11,2,10814],
  [7054,8,119,1,1022],
  [7058,18,119,1,4398],
  [7064,20,119,1,11202],
  [7287,7,121,1,3209],
  [7295,17,121,1,4398],
  [7323,14,108,1,12688],
  [7331,20,316,2,19338],
  [7343,12,110,1,6127],
  [7538,17,123,1,4398],
  [7556,15,109,1,12688],
  [7578,13,111,1,6127],
  [7779,14,125,1,4398],
  [7793,20,125,1,11202],
  [7795,8,123,1,18305],
  [7815,76,96,2,19096],
  [7817,14,112,1,12688],
  [8044,20,127,1,11202],
  [8048,48,159,1,19015],
  [8068,28,267,1,19257],
  [8072,116,8,3,12455],
  [8291,17,129,1,4398],
  [8293,18,129,1,4398],
  [8303,53,149,1,19015],
  [8329,118,8,3,12455],
  [8335,16,114,3,12769],
  [8552,18,131,1,4398],
  [8562,17,130,2,12038],
  [8566,10,131,1,3209],
  [8578,50,163,1,19015],
  [8582,56,146,1,19015],
  [8590,46,177,1,19257],
  [8598,13,119,1,6127],
  [8813,17,133,1,4398],
  [8819,9,133,1,1022],
  [8825,89,95,1,19015],
  [8831,71,119,1,19015],
  [8839,11,133,1,3209],
  [9092,29,263,4,19500],
  [9098,63,138,1,19015],
  [9110,15,121,1,12688],
  [9122,14,122,1,12688],
  [9124,52,167,1,19015],
  [9357,9,137,1,1022],
  [9369,10,137,2,3533],
  [9371,89,101,1,19015],
  [9383,15,123,1,12688],
  [9624,8,139,1,1022],
  [9644,89,104,1,19015],
  [9662,62,149,1,19015],
  [9897,7,141,1,3209],
  [9903,8,141,1,1022],
  [9915,8,139,1,18305],
  [9925,8,139,2,18521],
  [9927,18,141,2,4426],
  [9935,16,138,3,17629],
  [10182,14,143,1,4398],
  [10190,18,143,1,4398],
  [10194,9,143,1,1022],
  [10196,20,143,1,11202],
  [10214,11,143,1,3209],
  [10467,7,145,1,3209],
  [10475,17,145,1,4398],
  [10483,20,145,1,11202],
  [10766,17,147,1,4398],
  [10772,9,147,1,1022],
  [10776,8,145,1,18305],
  [10782,10,147,1,3209],
  [10786,60,172,1,19015],
  [11069,20,149,1,11202],
  [11083,18,149,2,4426],
  [11091,134,78,2,19096],
  [11354,14,151,1,4398],
  [11366,9,151,1,1022],
  [11370,8,149,1,18305],
  [11378,10,151,2,3533],
  [11380,40,269,1,19257],
  [11669,9,153,1,1022],
  [11671,20,153,1,11202],
  [11673,8,151,1,18305],
  [11675,138,12,3,12455],
  [11689,11,153,1,3209],
  [11695,129,21,4,18962],
  [11962,7,155,1,3209],
  [11964,14,155,1,4398],
  [11976,9,155,1,1022],
  [11982,105,110,1,19015],
  [11992,18,155,2,4426],
  [11996,11,155,1,3209],
  [12002,149,76,2,19096],
  [12279,8,157,1,1022],
  [12293,46,248,2,19338],
  [12303,105,113,1,19015],
  [12311,18,140,2,13012],
  [12590,14,159,1,4398],
  [12602,9,159,1,1022],
  [12612,10,159,1,3209],
  [12622,11,159,1,3209],
  [12632,139,86,2,19096],
  [12634,76,160,1,19015],
  [12917,18,161,1,4398],
  [12941,11,161,1,3209],
  [12945,105,119,1,19015],
  [12953,126,36,3,12455],
  [12965,116,106,2,19096],
  [13236,8,163,1,1022],
  [13258,76,168,1,19015],
  [13264,11,163,1,3209],
  [13270,77,166,1,19015],
  [13274,18,146,2,13012],
  [13557,7,165,1,3209],
  [13565,17,165,1,4398],
  [13577,44,286,2,19338],
  [13587,105,125,1,19015],
  [13595,64,200,2,19338],
  [13607,143,20,3,12455],
  [13615,87,151,1,19015],
  [13619,51,255,1,19257],
  [13627,14,165,1,3209],
  [13894,8,167,1,1022],
  [13898,18,167,1,4398],
  [13914,96,140,1,19015],
  [13918,78,172,1,19015],
  [13922,11,167,1,3209],
  [13928,68,197,1,19257],
  [13934,102,132,1,19015],
  [13946,42,315,1,19257],
  [13958,14,167,1,3209],
  [14223,7,169,1,3209],
  [14237,9,169,1,1022],
  [14243,53,257,1,19257],
  [14247,10,169,1,3209],
  [14253,18,152,1,12688],
  [14263,43,315,1,19257],
  [14267,117,114,3,19177],
  [14285,89,155,1,19015],
  [14293,14,169,1,3209],
  [14295,15,155,1,12688],
  [14297,77,179,1,19257],
  [14562,7,171,1,3209],
  [14568,8,171,1,1022],
  [14572,18,171,1,4398],
  [14588,10,171,2,3533],
  [14598,98,144,1,19015],
  [14610,50,279,1,19257],
  [14614,82,172,1,19015],
  [14622,135,103,2,19096],
  [14624,101,140,1,19015],
  [14636,15,157,1,12688],
  [14921,20,173,1,11202],
  [14923,8,171,1,18305],
  [14955,19,170,3,17845],
  [14957,12,173,4,698],
  [14963,71,203,1,19257],
  [14967,158,90,2,19096],
  [14969,11,171,2,18521],
  [14971,91,159,1,19015],
  [14975,14,173,1,3209],
  [14979,69,209,1,19257],
  [15262,18,175,1,4398],
  [15270,8,173,1,18305],
  [15278,78,189,1,19257],
  [15286,11,175,1,3209],
  [15292,39,343,4,19500],
  [15298,88,168,1,19015],
  [15304,159,13,3,18962],
  [15316,109,136,1,19015],
  [15332,80,185,1,19257],
  [15342,14,162,1,12688],
  [15613,18,177,1,4398],
  [15627,10,177,1,3209],
  [15629,47,317,1,19257],
  [15639,11,177,2,3533],
  [15647,162,12,3,12455],
  [15659,62,238,2,19338],
  [15667,11,175,2,18521],
  [15669,162,92,2,19096],
  [15673,14,177,1,3209],
  [15683,15,163,1,12688],
  [15693,71,213,1,19257],
  [15968,18,179,1,4398],
  [15992,11,179,1,3209],
  [15998,18,162,1,12688],
  [16004,104,149,1,19015],
  [16010,140,109,2,19096],
  [16022,11,177,2,18521],
  [16034,74,209,1,19257],
  [16042,15,179,1,3209],
  [16052,14,166,1,12688],
  [16054,70,221,1,19257],
  [16323,8,181,1,1022],
  [16327,18,181,1,4398],
  [16333,20,181,1,11202],
  [16337,56,274,2,19338],
  [16347,18,181,2,4426],
  [16361,164,14,3,18962],
  [16365,150,104,2,19096],
  [16373,123,129,1,19015],
  [16379,18,164,2,13012],
  [16387,14,181,1,3209],
  [16395,68,228,2,19338],
  [16407,59,267,1,19257],
  [16411,170,8,3,6038],
  [16413,14,168,1,12688],
  [16682,14,183,1,4398],
  [16690,18,183,1,4398],
  [16694,9,183,1,1022],
  [16708,8,181,2,18521],
  [16736,49,312,3,19500],
  [16738,106,153,1,19015],
  [16742,102,159,1,19015],
  [16752,14,183,2,3533],
  [16754,116,140,1,19015],
  [16760,56,287,1,19257],
  [16772,171,9,4,6224],
  [16778,14,170,1,12688],
  [17047,7,185,1,3209],
  [17049,14,185,1,4398],
  [17055,17,185,1,4398],
  [17071,10,185,1,3209],
  [17075,8,183,2,18521],
  [17077,18,185,2,4426],
  [17087,162,99,3,19177],
  [17093,18,168,1,12688],
  [17103,53,309,1,19257],
  [17107,154,106,2,19096],
  [17117,14,185,1,3209],
  [17123,123,135,1,19015],
  [17133,113,147,1,19015],
  [17147,14,172,1,12688],
  [17418,7,187,1,3209],
  [17432,9,187,1,1022],
  [17454,11,187,2,3533],
  [17456,56,299,1,19257],
  [17468,19,184,3,17845],
  [17470,102,166,1,19015],
  [17478,113,150,1,19015],
  [17482,122,139,1,19015],
  [17492,14,187,4,3533],
  [17498,123,138,1,19015],
  [17502,15,187,1,3209],
  [17506,85,196,2,19338],
  [17799,8,189,1,1022],
  [17827,11,189,1,3209],
  [17831,16,186,3,17629],
  [17833,121,143,1,19015],
  [17843,18,172,1,12688],
  [17853,13,189,3,698],
  [17859,51,335,1,19257],
  [17867,105,165,1,19015],
  [17879,15,189,2,3533],
  [17883,71,243,1,19257],
  [18182,18,191,1,4398],
  [18186,9,191,1,1022],
  [18188,20,191,1,11202],
  [18192,51,334,2,19338],
  [18196,10,191,1,3209],
  [18202,109,162,1,19015],
  [18218,64,269,2,19338],
  [18230,104,170,1,19015],
  [18234,92,192,1,19257],
  [18238,112,158,1,19015],
  [18242,14,191,1,3209],
  [18244,14,191,2,3533],
  [18555,7,193,1,3209],
  [18563,17,193,1,4398],
  [18571,20,193,1,11202],
  [18579,10,193,1,3209],
  [18581,10,193,2,3533],
  [18595,86,206,2,19338],
  [18599,87,207,1,19257],
  [18607,170,103,3,19177],
  [18611,176,14,3,18962],
  [18629,18,176,2,13012],
  [18948,8,195,1,1022],
  [18950,17,195,1,4398],
  [18968,68,269,1,19257],
  [18986,92,200,1,19257],
  [18992,56,319,2,19338],
  [19002,61,294,2,19338],
  [19004,84,219,1,19257],
  [19014,14,195,2,3533],
  [19016,72,255,1,19257],
  [19022,114,162,1,19015],
  [19335,14,197,1,4398],
  [19343,18,197,1,4398],
  [19347,9,197,1,1022],
  [19349,20,197,1,11202],
  [19357,10,197,1,3209],
  [19379,18,194,3,17629],
  [19385,115,159,3,19500],
  [19395,117,161,1,19015],
  [19409,57,327,1,19257],
  [19736,17,199,1,4398],
  [19742,9,199,1,1022],
  [19744,20,199,1,11202],
  [19746,8,197,1,18305],
  [19752,10,199,1,3209],
  [19756,72,265,1,19257],
  [19772,55,338,2,19338],
  [19786,66,289,1,19257],
  [19792,11,197,2,18521],
  [19794,96,200,1,19257],
  [19798,14,199,1,3209],
  [19802,14,199,4,3533],
  [20127,7,201,1,3209],
  [20133,8,201,1,1022],
  [20135,17,201,1,4398],
  [20137,18,201,1,4398],
  [20143,20,201,1,11202],
  [20147,183,15,3,12455],
  [20157,18,201,2,4426],
  [20171,56,326,4,19500],
  [20183,17,197,4,17629],
  [20187,124,156,2,19338],
  [20199,14,201,2,3533],
  [20530,7,203,1,3209],
  [20546,20,203,1,11202],
  [20548,8,201,1,18305],
  [20556,10,203,2,3533],
  [20576,79,248,2,19338],
  [20578,138,145,1,19015],
  [20594,18,186,1,12688],
  [20937,7,205,1,3209],
  [20939,14,205,1,4398],
  [20947,18,205,1,4398],
  [20965,85,239,1,19257],
  [20975,16,202,3,17629],
  [20981,60,324,3,19419],
  [20987,137,149,1,19015],
  [21003,18,188,1,12688],
  [21348,7,207,1,3209],
  [21362,9,207,1,1022],
  [21366,8,205,1,18305],
  [21378,18,207,2,4426],
  [21382,11,207,1,3209],
  [21388,136,153,1,19015],
  [21394,97,211,2,19338],
  [21398,98,212,1,19257],
  [21404,137,152,1,19015],
  [21765,14,209,1,4398],
  [21769,8,209,1,1022],
  [21773,18,209,1,4398],
  [21779,20,209,1,11202],
  [21787,10,209,1,3209],
  [21803,87,243,1,19257],
  [21807,111,191,1,19257],
  [21811,12,209,3,698],
  [21815,69,295,3,19500],
  [21819,72,288,2,19338],
  [21821,137,155,1,19015],
  [22182,7,211,1,3209],
  [22206,10,211,1,3209],
  [22208,10,211,2,3533],
  [22210,8,209,2,18521],
  [22216,11,211,1,3209],
  [22232,19,208,3,17845],
  [22238,137,158,1,19015],
  [22613,17,213,1,4398],
  [22615,18,213,1,4398],
  [22623,8,211,1,18305],
  [22629,10,213,1,3209],
  [22635,18,213,2,4426],
  [22643,68,316,2,19338],
  [22653,113,195,1,19257],
  [23032,7,215,1,3209],
  [23034,14,215,1,4398],
  [23038,8,215,1,1022],
  [23060,8,213,2,18521],
  [23062,91,246,1,19257],
  [23066,11,215,1,3209],
  [23070,101,222,1,19257],
  [23078,113,196,2,19338],
  [23082,114,197,1,19257],
  [23469,8,217,1,1022],
  [23471,17,217,1,4398],
  [23477,9,217,1,1022],
  [23481,8,215,1,18305],
  [23487,10,217,1,3209],
  [23499,69,329,1,19257],
  [23503,9,217,7,698],
  [23509,18,214,3,17629],
  [23898,7,219,1,3209],
  [23906,17,219,1,4398],
  [23914,20,219,1,11202],
  [23916,8,217,1,18305],
  [23918,78,297,1,19257],
  [23922,10,219,1,3209],
  [23924,10,219,2,3533],
  [24343,8,221,1,1022],
  [24351,9,221,1,1022],
  [24363,10,221,2,3533],
  [24365,8,219,2,18521],
  [24371,11,221,1,3209],
  [24373,73,323,1,19257],
  [24782,14,223,1,4398],
  [24788,17,223,1,4398],
  [24808,8,221,2,18521],
  [24810,18,223,2,4426],
  [24814,11,223,1,3209],
  [25227,7,225,1,3209],
  [25237,18,225,1,4398],
  [25241,9,225,1,1022],
  [25243,20,225,1,11202],
  [25247,191,33,3,12455],
  [25684,8,227,1,1022],
  [25686,17,227,1,4398],
  [25692,9,227,1,1022],
  [25694,20,227,1,11202],
  [25698,98,255,1,19257],
  [26139,8,229,1,1022],
  [26141,17,229,1,4398],
  [26143,18,229,1,4398],
  [26147,9,229,1,1022],
  [26151,8,227,1,18305],
  [26153,98,256,2,19338],
  [26610,8,229,1,18305],
  [27524,14,235,1,4398],
  [27530,17,235,1,4398],
  [27995,14,237,1,4398]
];


export function generate347(model = capacityModel()) {
  const totals = model.missing.map(internal => internal + 1);
  const two = homogeneousTwo(target, totals, 512);
  assert.equal(two.rows.length, 4009);
  const remaining = new Set(two.remaining);
  const rows = two.rows.slice();
  for (const row of exceptionalThree) {
    assert.ok(remaining.delete(row[0]));
    rows.push([target, ...row]);
  }
  rows.sort((a,b) => a[1] - b[1]);
  assert.equal(rows.length, 4499);
  assert.deepEqual([...remaining].sort((a,b) => a-b), [21368,24357]);
  assert.equal(digest(rows), "64099d8b9af154aac0c9543098fa24aa0a28f90b927106f449fdfad7eab36f93");
  return {rows, remaining:[...remaining].sort((a,b) => a-b)};
}

// Optional reproduction of the bounded searches that found the exceptional
// homogeneous rows. The default verifier checks their explicit certificates.
export function rediscover347Exceptions(onProgress = () => {}) {
  const model = capacityModel();
  const two = homogeneousTwo(target, model.missing.map(value => value+1), 512);
  let remaining = two.remaining;
  const rows = [];
  const phases = [];
  for (const markerSize of [1,2,3,4,7]) {
    const result = homogeneousFixedThird(target, remaining, markerSize, 512);
    rows.push(...result.rows);
    remaining = result.remaining;
    phases.push({markerSize, covered:result.rows.length, remaining:remaining.length});
    onProgress(phases.at(-1));
  }
  rows.sort((a,b) => a[1] - b[1]);
  assert.deepEqual(rows.map(row => row.slice(1)), exceptionalThree);
  assert.deepEqual(remaining, [21368,24357]);
  return {phases,exceptionalRows:rows.length,digest:digest(exceptionalThree)};
}

export function verify347(onProgress = () => {}) {
  const bound = runBound28Audit();
  assert.equal(bound.matchingMaximum,15);
  const model = capacityModel();
  const primitiveAudit = auditCapacity(model);
  const {rows} = generate347(model);
  const requiredTotals = model.missing.map(value => value+1);
  const remaining = new Set(requiredTotals);
  let edges = 0;
  let patterns = 0;
  let maxAnchors = 0;
  const markerCounts = {};

  for (let index = 0; index < rows.length; index++) {
    const [claimedTarget,total,a,b,d,code] = rows[index];
    assert.equal(claimedTarget,target);
    assert.ok(remaining.delete(total));
    const literal = verifyGraph([target],total,a,b,d,code);
    edges += literal.edges;
    patterns += literal.patterns;
    maxAnchors = Math.max(maxAnchors,literal.order);
    markerCounts[d] = (markerCounts[d] || 0) + 1;
    if ((index+1)%500 === 0) onProgress({homogeneousGraphs:index+1});
  }
  assert.deepEqual([edges,patterns,maxAnchors],[88729607,26389617,417]);

  const f9 = verifyF9();
  for (const witness of f9.witnesses) {
    assert.ok(remaining.delete(witness.total));
  }
  assert.equal(remaining.size,0);
  assert.equal(digest(requiredTotals),"60215f347c7add50040d4262e6312e1e3ea4d0db0e1469f24b073e330a0ee58c");
  return {
    status:"COMPLETE_MATHEMATICAL_AND_LITERAL_CERTIFICATE",
    nativeLean:"pending",
    target,
    internalForbidden:346,
    capacity:{
      base:model.base,lastBandOrder:model.lastOrder,cutoff:model.cutoff,
      boundaryOrder:253,boundaryCells:model.capacity[253].cells,
      minimumBandExcess:model.minimumExcess,
      finiteOrdersThrough:256,missingInternal:model.missing.length,
      largestMissingInternal:model.missing.at(-1),
      componentCellTableSha256:digest(model.single.map(value => value.cells)),
      twoComponentTableSha256:digest(model.capacity),
      primitiveAudit
    },
    finite:{
      requiredPairs:requiredTotals.length,
      homogeneousGraphs:rows.length,
      homogeneousEdges:edges,
      homogeneousPrefixPalettes:patterns,
      maximumHomogeneousAnchors:maxAnchors,
      markerCounts,
      homogeneousRowsSha256:digest(rows),
      exceptionalRowsSha256:digest(exceptionalThree),
      requiredTotalsSha256:digest(requiredTotals),
      fieldGraphs:f9.witnesses.length,
      totalFiniteEdges:edges+f9.witnesses.reduce((sum,row) => sum+row.finiteEdges,0),
      remainingPairs:remaining.size
    },
    f9
  };
}

export {capacityModel, verifyF9, auditCapacity};

if (import.meta.url === new URL(process.argv[1],"file:").href) {
  if (process.argv.includes("--rediscover")) {
    console.log(JSON.stringify(rediscover347Exceptions(),null,2));
  }
  console.log(JSON.stringify(verify347(),null,2));
}
