// Enumeration of affine layer supports, using the direction bases of matching347.mjs.
import assert from "node:assert/strict";
import {criticalPatterns, matchingBound} from "./matching34.mjs";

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


function range(n) {
  return Array.from({length: n}, (_, i) => i);
}

function someSubset(values, size, test, start = 0, selected = []) {
  if (size === 0) return Boolean(test(selected));
  for (let index = start; index <= values.length - size; index++) {
    selected.push(values[index]);
    const found = someSubset(values, size - 1, test, index + 1, selected);
    selected.pop();
    if (found) return true;
  }
  return false;
}

function inverseLayers(prime, layers) {
  return layers.map(layer => {
    const inverse = Array(prime * prime);
    layer.forEach(([x, y], label) => { inverse[x * prime + y] = label; });
    return inverse;
  });
}

// Translate the first values of both coordinates to zero. A single scalar
// then sends one coordinate difference to one, preserving all directions.
function normalizedGrid(prime, inverses, width, height, test) {
  const nonzero = range(prime).slice(1);
  const beyondOne = nonzero.slice(1);
  for (let id = 0; id < inverses.length; id++) {
    const point = (x, y) => inverses[id][x * prime + y];
    const found = someSubset(beyondOne, width - 2, otherX =>
      someSubset(nonzero, height - 1, otherY => {
        const xs = [0, 1, ...otherX];
        const ys = [0, ...otherY];
        for (const transpose of width === height ? [false] : [false, true]) {
          const grid = xs.flatMap(x => ys.map(y => transpose ? point(y, x) : point(x, y)));
          if (test(id, grid)) return true;
        }
        return false;
      })
    );
    if (found) return true;
  }
  return false;
}

function bitCounts(prime) {
  const counts = new Uint8Array(1 << prime);
  for (let i = 1; i < counts.length; i++) counts[i] = counts[i >> 1] + (i & 1);
  return counts;
}

// Minimum endpoints for each possible number of usable cells on these labels.
// Costs include both projections of every selected cell. Each layer is used once.
function hasSeventeen(prime, layers, labels, counts) {
  const subsetCount = 1 << labels.length;
  const budget = 31 - 2 * labels.length;
  const left = new Uint16Array(subsetCount);
  const right = new Uint16Array(subsetCount);
  let previous = Array(18).fill(99);
  previous[0] = 0;
  for (const layer of layers) {
    const costs = Array(labels.length + 1).fill(99);
    costs[0] = 0;
    for (let mask = 1; mask < subsetCount; mask++) {
      const i = 31 - Math.clz32(mask & -mask);
      const rest = mask & (mask - 1);
      const [x, y] = layer[labels[i]];
      left[mask] = left[rest] | (1 << x);
      right[mask] = right[rest] | (1 << y);
      const size = counts[mask];
      costs[size] = Math.min(costs[size], counts[left[mask]] + counts[right[mask]]);
    }
    const next = Array(18).fill(99);
    for (let old = 0; old <= 17; old++) {
      if (previous[old] > budget) continue;
      for (let extra = 0; extra < costs.length && old + extra <= 17; extra++) {
        next[old + extra] = Math.min(next[old + extra], previous[old] + costs[extra]);
      }
    }
    previous = next;
  }
  return previous[17] <= budget;
}

function denseCases(prime, layers, inverses, counts) {
  const seen = new Set();
  const points = range(prime * prime);
  let generated = 0;
  function checkSeven(labels) {
    generated++;
    const key = labels.slice().sort((a, b) => a - b).join(",");
    if (seen.has(key)) return;
    seen.add(key);
    assert.ok(!hasSeventeen(prime, layers, labels, counts));
  }
  normalizedGrid(prime, inverses, 2, 3, (_, grid) => {
    for (const extra of points) if (!grid.includes(extra)) checkSeven([...grid, extra]);
  });
  normalizedGrid(prime, inverses, 3, 3, (_, grid) =>
    someSubset(grid, 7, labels => { checkSeven(labels); })
  );
  let sevenOfEight = 0;
  normalizedGrid(prime, inverses, 2, 4, (_, grid) =>
    someSubset(grid, 7, labels => {
      sevenOfEight++;
      assert.ok(!hasSeventeen(prime, layers, labels, counts));
    })
  );
  let eightOnSix = 0;
  for (const [b, c] of [[2, 4], [3, 3]]) {
    normalizedGrid(prime, inverses, b, c, (_, grid) =>
      someSubset(grid, 8, labels => {
        eightOnSix++;
        assert.ok(!hasSeventeen(prime, layers, labels, counts));
      })
    );
  }
  return {generated, unique: seen.size, sevenOfEight, eightOnSix};
}

function canAssign(layers, labels, footprints, available, counts, index = 0) {
  if (index === footprints.length) return true;
  const [cells, budget] = footprints[index];
  for (const id of available) {
    const found = someSubset(labels, cells, selected => {
      let left = 0;
      let right = 0;
      for (const point of selected) {
        const [x, y] = layers[id][point];
        left |= 1 << x;
        right |= 1 << y;
      }
      if (counts[left] + counts[right] > budget) return false;
      return canAssign(layers, labels, footprints, available.filter(i => i !== id), counts, index + 1);
    });
    if (found) return true;
  }
  return false;
}

// Select two layers on the same t labels. They must share at least e1+e2-t
// labels. Extend those mandatory points to every possible second rectangle,
// and pad their union with any free field labels before testing other layers.
function twoLayerCases(prime, layers, inverses, counts, t, first, second, rest) {
  const points = range(prime * prime);
  const values = range(prime);
  const [e1, h1] = first;
  const [e2, h2] = second;
  let generated = 0;
  let inspected = 0;

  function firstSelected(id, labels) {
    generated++;
    for (let other = 0; other < layers.length; other++) {
      if (id === other) continue;
      const available = range(layers.length).filter(i => i !== id && i !== other);
      const seen = new Set();
      const inspect = selected => {
        const key = selected.slice().sort((a, b) => a - b).join(",");
        if (seen.has(key)) return false;
        seen.add(key);
        inspected++;
        return canAssign(layers, selected, rest, available, counts);
      };
      const found = someSubset(labels, e1 + e2 - t, required => {
        const xNeeded = [...new Set(required.map(i => layers[other][i][0]))];
        const yNeeded = [...new Set(required.map(i => layers[other][i][1]))];
        const xFree = values.filter(x => !xNeeded.includes(x));
        const yFree = values.filter(y => !yNeeded.includes(y));
        for (let width = 1; width < h2; width++) {
          const height = h2 - width;
          if (width * height < e2 || width < xNeeded.length || height < yNeeded.length) continue;
          const complete = someSubset(xFree, width - xNeeded.length, addX =>
            someSubset(yFree, height - yNeeded.length, addY => {
              const grid = [...xNeeded, ...addX].flatMap(x =>
                [...yNeeded, ...addY].map(y => inverses[other][x * prime + y])
              );
              const free = grid.filter(i => !required.includes(i));
              return someSubset(free, e2 - required.length, add => {
                const union = [...new Set([...labels, ...required, ...add])];
                if (union.length > t) return false;
                if (union.length === t) return inspect(union);
                return someSubset(points.filter(i => !union.includes(i)), t - union.length,
                  pad => inspect([...union, ...pad]));
              });
            })
          );
          if (complete) return true;
        }
        return false;
      });
      assert.ok(!found);
    }
  }
  normalizedGrid(prime, inverses, 2, h1 - 2, (id, grid) =>
    someSubset(grid, e1, labels => { firstSelected(id, labels); })
  );
  return {t, first, second, rest, generated, inspected};
}

const branches = [
  [7, [4, 4], [6, 6], [[7, 7]]],
  [7, [5, 5], [4, 4], [[4, 4], [4, 4]]],
  [7, [5, 5], [5, 5], [[7, 7]]],
  [7, [5, 5], [6, 6], [[6, 6]]],
  [8, [6, 5], [7, 6], [[4, 4]]],
  [8, [6, 5], [6, 5], [[5, 5]]],
];

function shapeKey(types) {
  return types.map(([e, h]) => e + "/" + h).sort().join(",");
}

function checkFootprints() {
  const bounds = range(16).map(t => matchingBound(31, t));
  assert.deepEqual(bounds.flatMap((e, t) => e >= 17 ? [t] : []), [6, 7, 8, 9]);
  const report = [];
  for (const t of [6, 7, 8, 9]) {
    const patterns = criticalPatterns(31, t, 17);
    const remaining = new Set(branches.filter(row => row[0] === t).map(row =>
      shapeKey([row[1], row[2], ...row[3]])
    ));
    for (const pattern of patterns) {
      const minimum = pattern.reduce((sum, row) => sum + row.collisions, 0);
      const types = pattern.map(row => [row.cells, row.endpoints]);
      if (t === 6) continue;
      assert.ok(minimum > (t - 1) * (t - 2) / 2);
      const has = (e, h) => types.some(([v, w]) => v === e && w === h);
      if (t === 7 && (has(6, 5) || has(7, 6))) continue;
      if (t === 8 && has(8, 6)) continue;
      if (t === 9) {
        assert.ok([[[8, 6], [9, 6]], [[8, 6], [9, 7]], [[9, 6], [8, 7]]]
          .some(key => shapeKey(key) === shapeKey(types)));
      } else {
        assert.ok(remaining.delete(shapeKey(types)));
      }
    }
    assert.equal(remaining.size, 0);
    report.push({t, patterns: patterns.length});
  }
  return {bounds, report};
}

function projectionCheck(prime, layers, inverses) {
  let projections = 0;
  normalizedGrid(prime, inverses, 3, 3, (id, grid) => {
    for (let other = 0; other < layers.length; other++) {
      if (id === other) continue;
      for (const coordinate of [0, 1]) {
        assert.ok(new Set(grid.map(i => layers[other][i][coordinate])).size >= 5);
        projections++;
      }
    }
  });
  return projections;
}

function fiveElementCounterexample() {
  const labels = [0, 1, 2, 5, 6, 15, 17];
  const endpoints = [
    [[0, 1, 2, 4], [0, 1, 3]],
    [[2, 3], [3, 4]],
    [[0, 1, 2], [0, 1, 2]],
  ];
  const layers = fieldCoordinates(5);
  const cells = endpoints.map(([left, right], i) => labels.filter(label => {
    const [x, y] = layers[i][label];
    return left.includes(x) && right.includes(y);
  }).length);
  const anchors = 2 * labels.length + endpoints.flat().reduce((sum, side) => sum + side.length, 0);
  assert.deepEqual(cells, [7, 4, 6]);
  assert.equal(anchors, 31);
  return {labels, endpoints, cells, anchors};
}

export function verifyGeometry463() {
  const footprints = checkFootprints();
  const fields = [];
  for (const prime of [7, 11]) {
    const layers = fieldCoordinates(prime);
    const inverses = inverseLayers(prime, layers);
    const counts = bitCounts(Math.max(prime, 8));
    const dense = denseCases(prime, layers, inverses, counts);
    const sparse = branches.map(row => twoLayerCases(prime, layers, inverses, counts, ...row));
    fields.push({prime, dense, sparse, projections: projectionCheck(prime, layers, inverses)});
  }
  return {footprints, fields, fiveElementCounterexample: fiveElementCounterexample()};
}

export {fieldCoordinates};
