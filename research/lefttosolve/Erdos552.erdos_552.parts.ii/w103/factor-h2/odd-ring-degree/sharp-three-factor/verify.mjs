function invariant(value, message) {
  if (!value) throw new Error(message);
}

function mod(value, modulus) {
  return ((value % modulus) + modulus) % modulus;
}

function primeField(p) {
  return {
    name: "F" + p,
    size: p,
    add: (a, b) => mod(a + b, p),
    sub: (a, b) => mod(a - b, p),
    mul: (a, b) => mod(a * b, p),
  };
}

const field9 = {
  name: "F3[T]/(T^2+1)",
  size: 9,
  add(a, b) {
    return mod(a % 3 + b % 3, 3)
      + 3 * mod(Math.floor(a / 3) + Math.floor(b / 3), 3);
  },
  sub(a, b) {
    return mod(a % 3 - b % 3, 3)
      + 3 * mod(Math.floor(a / 3) - Math.floor(b / 3), 3);
  },
  mul(a, b) {
    const constant = (a % 3) * (b % 3)
      + 2 * Math.floor(a / 3) * Math.floor(b / 3);
    const linear = (a % 3) * Math.floor(b / 3)
      + Math.floor(a / 3) * (b % 3);
    return mod(constant, 3) + 3 * mod(linear, 3);
  },
};

function verifyField(field) {
  const values = Array.from({ length: field.size }, (_, i) => i);
  invariant(field.size % 2 === 1 && field.size >= 3, "Odd field size");
  for (const a of values) {
    invariant(field.add(a, 0) === a && field.mul(a, 1) === a, "Identity");
    invariant(a === 0 || values.some(b => field.mul(a, b) === 1), "Inverse");
    for (const b of values) {
      invariant(values.includes(field.add(a, b)), "Addition closure");
      invariant(values.includes(field.mul(a, b)), "Multiplication closure");
      invariant(values.includes(field.sub(a, b)), "Subtraction closure");
      invariant(field.add(field.sub(a, b), b) === a, "Subtraction");
      invariant(field.add(a, b) === field.add(b, a), "Addition symmetry");
      invariant(field.mul(a, b) === field.mul(b, a), "Multiplication symmetry");
      for (const c of values) {
        invariant(
          field.add(field.add(a, b), c) === field.add(a, field.add(b, c)),
          "Addition associativity",
        );
        invariant(
          field.mul(field.mul(a, b), c) === field.mul(a, field.mul(b, c)),
          "Multiplication associativity",
        );
        invariant(
          field.mul(a, field.add(b, c))
            === field.add(field.mul(a, b), field.mul(a, c)),
          "Distributivity",
        );
      }
    }
  }
}

function verifyLift(field) {
  verifyField(field);
  const r = field.size;
  const ringOrder = 3 * r;
  const vertexCount = ringOrder * ringOrder;
  const exceptional = [0, 1, field.sub(0, 1)];
  invariant(new Set(exceptional).size === 3, "Three distinct differences");

  function classAdjacent(i, j) {
    const firstDifference = mod(Math.floor(i / r) - Math.floor(j / r), 3);
    const secondDifference = field.sub(i % r, j % r);
    const index = exceptional.indexOf(secondDifference);
    return index < 0 ? firstDifference === 0 : firstDifference !== index;
  }

  function ringMultiply(i, j) {
    const first = mod(Math.floor(i / r) * Math.floor(j / r), 3);
    return first * r + field.mul(i % r, j % r);
  }

  function ringSubtract(i, j) {
    const first = mod(Math.floor(i / r) - Math.floor(j / r), 3);
    return first * r + field.sub(i % r, j % r);
  }

  const labels = Array.from({ length: ringOrder }, (_, i) => i);
  const rows = labels.map(i => labels.filter(j => classAdjacent(i, j)));
  for (const i of labels) {
    invariant(rows[i].length === r + 3, "Class degree");
    invariant(!rows[i].includes(i), "Class irreflexivity");
    invariant(rows[i].every(j => classAdjacent(j, i)), "Class symmetry");
  }

  for (let b = 0; b < r; b++) {
    const triple = [rows[b], rows[r + b], rows[2 * r + b]];
    invariant(new Set(triple.flat()).size === ringOrder, "Triple union");
    invariant(
      triple[0].filter(x => triple[1].includes(x) && triple[2].includes(x)).length === 0,
      "Empty triple intersection",
    );
    for (let a = 0; a < 3; a++) {
      for (let c = a + 1; c < 3; c++) {
        invariant(
          triple[a].filter(x => triple[c].includes(x)).length === 3,
          "Pairwise intersection reaches the upper bound",
        );
      }
    }
  }

  const commonNeighborCounts = new Uint8Array(vertexCount * vertexCount);
  let neighborPairs = 0;
  for (let center = 0; center < vertexCount; center++) {
    const label = Math.floor(center / ringOrder);
    const value = center % ringOrder;
    const neighbors = rows[label].map(
      j => j * ringOrder + ringSubtract(ringMultiply(label, j), value),
    );
    invariant(new Set(neighbors).size === r + 3, "Lift degree");
    for (const neighbor of neighbors) {
      invariant(neighbor !== center, "Lift irreflexivity");
      const otherLabel = Math.floor(neighbor / ringOrder);
      const otherValue = neighbor % ringOrder;
      invariant(classAdjacent(otherLabel, label), "Reverse class edge");
      invariant(
        ringSubtract(ringMultiply(otherLabel, label), otherValue) === value,
        "Reverse matching edge",
      );
    }
    for (let a = 0; a < neighbors.length; a++) {
      for (let b = a + 1; b < neighbors.length; b++) {
        const low = Math.min(neighbors[a], neighbors[b]);
        const high = Math.max(neighbors[a], neighbors[b]);
        const key = low * vertexCount + high;
        commonNeighborCounts[key]++;
        neighborPairs++;
        invariant(commonNeighborCounts[key] === 1, "Two distinct common neighbors");
      }
    }
  }
  return {
    field: field.name,
    field_order: r,
    ring_order: ringOrder,
    vertices: vertexCount,
    regular_degree: r + 3,
    directed_edges: vertexCount * (r + 3),
    neighbor_pair_checks: neighborPairs,
    maximum_common_neighbors: 1,
    symmetric: true,
    irreflexive: true,
    upper_bound_saturated: true,
  };
}

const fields = [primeField(3), primeField(5), primeField(7), field9, primeField(11), primeField(13)];
const results = fields.map(verifyLift);
console.log(JSON.stringify({
  verification: "passed",
  scope: "Exact finite field axioms and every vertex-neighborhood pair of six full lifts",
  results,
}, null, 2));
