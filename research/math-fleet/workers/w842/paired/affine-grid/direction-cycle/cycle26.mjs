/**
 * Private audit of the 26-anchor, degree-two affine construction.
 * Pure JavaScript: no I/O, imports, repository access, or external jobs.
 *
 * After saving as cycle26.mjs, run:
 * node --input-type=module -e "import('./cycle26.mjs').then(m => console.log(JSON.stringify(m.runCycleAudit(), null, 2)))"
 *
 * This checks normalized critical configurations over F5, F7 and F11.
 * It supplements the general geometric proof; it is not a Lean receipt.
 */

function bitCount(value) {
  let count = 0;
  while (value !== 0) {
    value &= value - 1;
    count++;
  }
  return count;
}

export function fieldGeometry(prime) {
  if (![5, 7, 11].includes(prime)) {
    throw new Error("This audit is restricted to the three declared primes.");
  }
  const mod = value => ((value % prime) + prime) % prime;
  const directions = Array.from({length: prime}, (_, slope) => [1, slope]);
  directions.push([0, 1]);
  const edges = Array.from(
    {length: prime + 1},
    (_, index) => [index, (index + 1) % (prime + 1)]
  );

  function coordinates(point, first, second) {
    const [a, b] = directions[first];
    const [c, d] = directions[second];
    const determinant = mod(a * d - b * c);
    let inverse = 1;
    while (inverse < prime && mod(inverse * determinant) !== 1) {
      inverse++;
    }
    if (inverse === prime) {
      throw new Error("The two directions are not independent.");
    }
    return [
      mod(inverse * (d * point[0] - c * point[1])),
      mod(inverse * (a * point[1] - b * point[0]))
    ];
  }
  return {mod, directions, edges, coordinates};
}

function combineLayers(previous, layer, budget) {
  const next = Array(budget + 1).fill(-1);
  for (let used = 0; used <= budget; used++) {
    if (previous[used] < 0) continue;
    for (let cost = 0; used + cost <= budget; cost++) {
      if (layer[cost] < 0) continue;
      next[used + cost] = Math.max(
        next[used + cost],
        previous[used] + layer[cost]
      );
    }
  }
  return next;
}

export function subsetMaximum(prime, points, budget) {
  const geometry = fieldGeometry(prime);
  const subsetCount = 1 << points.length;
  let total = Array(budget + 1).fill(-1);
  total[0] = 0;

  for (const [first, second] of geometry.edges) {
    const positions = points.map(
      point => geometry.coordinates(point, first, second)
    );
    const left = new Int32Array(subsetCount);
    const right = new Int32Array(subsetCount);
    const layer = Array(budget + 1).fill(-1);
    layer[0] = 0;

    // For a selected label subset, retain just the endpoints it uses.
    // Conversely, the full labels of any endpoint selection occur here.
    for (let mask = 1; mask < subsetCount; mask++) {
      const lowestBit = mask & -mask;
      const index = 31 - Math.clz32(lowestBit);
      const remainder = mask ^ lowestBit;
      left[mask] = left[remainder] | (1 << positions[index][0]);
      right[mask] = right[remainder] | (1 << positions[index][1]);
      const cost = bitCount(left[mask]) + bitCount(right[mask]);
      if (cost <= budget) {
        layer[cost] = Math.max(layer[cost], bitCount(mask));
      }
    }
    total = combineLayers(total, layer, budget);
  }
  return Math.max(...total);
}

export function endpointMaximum(prime, points, budget) {
  const geometry = fieldGeometry(prime);
  const endpointMaskCount = 1 << prime;
  const sizes = Array.from(
    {length: endpointMaskCount},
    (_, mask) => bitCount(mask)
  );
  let total = Array(budget + 1).fill(-1);
  total[0] = 0;

  for (const [first, second] of geometry.edges) {
    const positions = points.map(
      point => geometry.coordinates(point, first, second)
    );
    const layer = Array(budget + 1).fill(-1);

    // Independent layer enumeration: actual endpoint masks, not label subsets.
    for (let left = 0; left < endpointMaskCount; left++) {
      for (let right = 0; right < endpointMaskCount; right++) {
        const cost = sizes[left] + sizes[right];
        if (cost > budget) continue;
        let cells = 0;
        for (const [x, y] of positions) {
          if ((left & (1 << x)) && (right & (1 << y))) {
            cells++;
          }
        }
        layer[cost] = Math.max(layer[cost], cells);
      }
    }
    total = combineLayers(total, layer, budget);
  }
  return Math.max(...total);
}

export function normalizedCriticalSets(prime) {
  const geometry = fieldGeometry(prime);
  const {mod, directions, edges, coordinates} = geometry;
  const configurations = [];

  // A rectangle: normalize its first nonzero side by common scaling.
  for (const [first, second] of edges) {
    for (let scale = 1; scale < prime; scale++) {
      const u = directions[first];
      const v = directions[second].map(value => mod(scale * value));
      configurations.push({
        labels: 4,
        budget: 18,
        points: [[0, 0], u, v, [mod(u[0] + v[0]), mod(u[1] + v[1])]]
      });
    }
  }

  // Two pentomino pairs share their unique two-projection direction.
  // Their common three-point row is an arithmetic progression.
  for (let middle = 0; middle <= prime; middle++) {
    const left = (middle + prime) % (prime + 1);
    const right = (middle + 1) % (prime + 1);
    const u = directions[middle];
    const [coefficient] = coordinates(u, left, right);
    const v = directions[left].map(value => mod(coefficient * value));
    configurations.push({
      labels: 5,
      budget: 16,
      points: [
        [0, 0],
        u,
        u.map(value => mod(2 * value)),
        v,
        [mod(u[0] + v[0]), mod(u[1] + v[1])]
      ]
    });
  }

  // A full 2 by 3 grid: normalize the two-point side to {0,1},
  // and translate one of the three coordinates to zero.
  for (const edge of edges) {
    for (const [first, second] of [edge, [edge[1], edge[0]]]) {
      for (let a = 1; a < prime; a++) {
        for (let b = a + 1; b < prime; b++) {
          const u = directions[first];
          const v = directions[second];
          const points = [];
          for (let x = 0; x < 2; x++) {
            for (const y of [0, a, b]) {
              points.push([
                mod(x * u[0] + y * v[0]),
                mod(x * u[1] + y * v[1])
              ]);
            }
          }
          configurations.push({labels: 6, budget: 14, points});
        }
      }
    }
  }

  for (const configuration of configurations) {
    const distinct = new Set(configuration.points.map(point => point.join(",")));
    if (distinct.size !== configuration.labels) {
      throw new Error("A normalized point set has repeated labels.");
    }
  }
  return configurations;
}

export function runCycleAudit() {
  const fields = [];
  let totalConfigurations = 0;
  let independentConfigurations = 0;

  for (const prime of [5, 7, 11]) {
    const sections = new Map([4, 5, 6].map(labels => [
      labels,
      {labels, configurations: 0, endpointBudget: 26 - 2 * labels, maximum: 0}
    ]));

    for (const configuration of normalizedCriticalSets(prime)) {
      const {labels, budget, points} = configuration;
      const maximum = subsetMaximum(prime, points, budget);
      if (maximum > 14) {
        throw new Error(JSON.stringify({prime, configuration, maximum}));
      }
      if (prime === 5) {
        const independent = endpointMaximum(prime, points, budget);
        if (independent !== maximum) {
          throw new Error(JSON.stringify({
            prime, configuration, subsetMaximum: maximum, endpointMaximum: independent
          }));
        }
        independentConfigurations++;
      }
      const section = sections.get(labels);
      section.configurations++;
      section.maximum = Math.max(section.maximum, maximum);
      totalConfigurations++;
    }

    fields.push({
      prime,
      edges: fieldGeometry(prime).edges,
      sections: Array.from(sections.values())
    });
  }

  return {
    fields,
    totalConfigurations,
    independentEndpointAudit: {
      prime: 5,
      configurations: independentConfigurations,
      endpointMaskPairsPerLayer: 1024,
      agreed: true
    },
    status: "Numerical critical-configuration audit; no native formal proof claim."
  };
}
