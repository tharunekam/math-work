/**
 * Independent 28-anchor arithmetic and matching-direction audit.
 * Pure JavaScript, with no dependencies or I/O.
 *
 * node --input-type=module -e "import('./bound28.mjs').then(m => console.log(JSON.stringify(m.runBound28Audit(), null, 2)))"
 *
 * This supplements PROOF28.md. It is not a native formal proof receipt.
 */

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function triangle(n) {
  return n * (n - 1) / 2;
}

function endpointTypes(labels, budget) {
  const types = [];
  for (let cells = 1; cells <= labels; cells++) {
    for (let endpoints = 2; endpoints <= budget; endpoints++) {
      if (cells <= Math.floor(endpoints * endpoints / 4)) {
        types.push({cells, endpoints});
      }
    }
  }
  return types;
}

function localMaximum(labels, budget, restriction = null) {
  const limit = restriction ? restriction.limit : 0;
  const table = Array.from(
    {length: budget + 1},
    () => Array(limit + 1).fill(-1)
  );
  table[0][0] = 0;

  for (let used = 0; used <= budget; used++) {
    for (let count = 0; count <= limit; count++) {
      if (table[used][count] < 0) continue;
      for (const type of endpointTypes(labels, budget - used)) {
        const nextCount = count + (restriction && restriction.counts(type) ? 1 : 0);
        if (nextCount > limit) continue;
        const cost = used + type.endpoints;
        table[cost][nextCount] = Math.max(
          table[cost][nextCount],
          table[used][count] + type.cells
        );
      }
    }
  }
  return Math.max(...table.flat());
}

function criticalPatterns(labels, budget, target) {
  const types = endpointTypes(labels, budget);
  const patterns = [];

  function visit(firstType, remainingCells, remainingBudget, selected) {
    if (remainingCells === 0) {
      patterns.push(selected.slice());
      return;
    }
    for (let index = firstType; index < types.length; index++) {
      const type = types[index];
      if (type.cells > remainingCells || type.endpoints > remainingBudget) continue;
      selected.push([type.cells, type.endpoints]);
      visit(
        index,
        remainingCells - type.cells,
        remainingBudget - type.endpoints,
        selected
      );
      selected.pop();
    }
  }

  visit(0, target, budget, []);
  return patterns;
}

function convexPairs(total, classes) {
  const low = Math.floor(total / classes);
  return classes * triangle(low) + (total % classes) * low;
}

function collisionMinimum(cells, endpoints) {
  let minimum = Infinity;
  for (let left = 1; left < endpoints; left++) {
    const right = endpoints - left;
    if (cells > left * right) continue;
    minimum = Math.min(
      minimum,
      convexPairs(cells, left) + convexPairs(cells, right)
    );
  }
  return minimum;
}

function eightPointAudit(prime) {
  const mod = value => ((value % prime) + prime) % prime;
  let configurations = 0;
  let minimumNonAxisClasses = Infinity;
  let directionTests = 0;

  // Every three-element coordinate set can be translated and independently
  // scaled to {0,1,a}. These transformations preserve disjoint direction pairs.
  for (let a = 2; a < prime; a++) {
    for (let b = 2; b < prime; b++) {
      const grid = [];
      for (const x of [0, 1, a]) {
        for (const y of [0, 1, b]) grid.push([x, y]);
      }
      for (let omitted = 0; omitted < grid.length; omitted++) {
        const points = grid.filter((_, index) => index !== omitted);
        assert(new Set(points.map(point => point.join(","))).size === 8,
          "Repeated point in a normalized grid");
        assert(new Set(points.map(([x]) => x)).size === 3,
          "The vertical axis did not have three classes");
        assert(new Set(points.map(([, y]) => y)).size === 3,
          "The horizontal axis did not have three classes");

        for (let slope = 1; slope < prime; slope++) {
          const count = new Set(points.map(
            ([x, y]) => mod(y - slope * x)
          )).size;
          minimumNonAxisClasses = Math.min(minimumNonAxisClasses, count);
          directionTests++;
          assert(count >= 4, JSON.stringify({prime, points, slope, count}));
        }
        configurations++;
      }
    }
  }
  return {prime, configurations, directionTests, minimumNonAxisClasses};
}


function twoByFourAudit(prime) {
  const mod = value => ((value % prime) + prime) % prime;
  let configurations = 0;
  let directionTests = 0;
  let minimumNonRowClasses = Infinity;

  for (let a = 2; a < prime; a++) {
    for (let b = a + 1; b < prime; b++) {
      const points = [];
      for (const x of [0, 1]) {
        for (const y of [0, 1, a, b]) points.push([x, y]);
      }
      assert(new Set(points.map(([x]) => x)).size === 2,
        "The two-row direction did not have two classes");
      for (let slope = 0; slope < prime; slope++) {
        const count = new Set(points.map(
          ([x, y]) => mod(y - slope * x)
        )).size;
        minimumNonRowClasses = Math.min(minimumNonRowClasses, count);
        directionTests++;
        assert(count >= 4, JSON.stringify({prime, points, slope, count}));
      }
      configurations++;
    }
  }
  return {prime, configurations, directionTests, minimumNonRowClasses};
}

export function runBound28Audit() {
  const generic = [];
  const oneCopy = [];
  const matchingPairBound = [];

  for (let labels = 0; labels <= 14; labels++) {
    const budget = 28 - 2 * labels;
    const unrestricted = localMaximum(labels, budget);
    generic.push(unrestricted);

    let restriction = null;
    if (labels === 4) {
      restriction = {
        limit: 1,
        counts: type => type.cells === 4 && type.endpoints === 4
      };
    } else if (labels === 5) {
      restriction = {
        limit: 2,
        counts: type => type.cells === type.endpoints
      };
    } else if (labels === 6) {
      restriction = {
        limit: 1,
        counts: type => type.cells === 6 && type.endpoints === 5
      };
    }
    oneCopy.push(localMaximum(labels, budget, restriction));
    matchingPairBound.push(Math.min(
      unrestricted,
      Math.floor((budget + triangle(labels)) / 2)
    ));
  }

  const expectedGeneric = [0,13,16,16,20,18,18,16,16,13,10,9,4,1,0];
  assert(JSON.stringify(generic) === JSON.stringify(expectedGeneric),
    "Unexpected generic endpoint table");
  assert(Math.max(...oneCopy) === 17, "One-copy cell bound failed");

  const seven = criticalPatterns(7, 14, 16);
  const eight = criticalPatterns(8, 12, 16);
  assert(JSON.stringify(seven) === JSON.stringify([[[4,4],[6,5],[6,5]]]),
    "Unexpected seven-label critical budget");
  assert(JSON.stringify(eight) === JSON.stringify([[[8,6],[8,6]]]),
    "Unexpected eight-label critical budget");

  const pairCollisionTotal = collisionMinimum(4, 4) + 2 * collisionMinimum(6, 5);
  assert(pairCollisionTotal === 22 && pairCollisionTotal > triangle(7),
    "The critical seven-label collision contradiction failed");

  const fields = [5, 7, 11].map(eightPointAudit);
  const fullRectangles = [5, 7, 11].map(twoByFourAudit);
  const matchingFinal = matchingPairBound.slice();
  matchingFinal[7] = Math.min(matchingFinal[7], 15);
  matchingFinal[8] = Math.min(matchingFinal[8], 15);
  assert(Math.max(...matchingFinal) === 15, "Matching cell bound failed");

  return {
    genericEndpointTable: generic,
    oneCopyGeometricTable: oneCopy,
    oneCopyMaximum: 17,
    matchingPairBoundTable: matchingPairBound,
    sevenLabelCriticalPatterns: seven,
    sevenLabelCollisionLowerBound: pairCollisionTotal,
    sevenLabelAvailablePairs: triangle(7),
    eightLabelCriticalPatterns: eight,
    normalizedEightPointFields: fields,
    normalizedEightPointConfigurations: fields.reduce((sum, row) => sum + row.configurations, 0),
    normalizedTwoByFourFields: fullRectangles,
    normalizedTwoByFourConfigurations: fullRectangles.reduce((sum, row) => sum + row.configurations, 0),
    matchingFinalTable: matchingFinal,
    matchingMaximum: 15,
    excludedInternalPalettes: {oneCopy: 342, matching: 346},
    status: "Executed arithmetic and normalized geometry audit; hand-proof inputs in PROOF28.md"
  };
}
