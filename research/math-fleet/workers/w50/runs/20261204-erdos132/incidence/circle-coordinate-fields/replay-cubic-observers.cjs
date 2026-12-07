// Coordinates lie in Q(cuberoot(2)). Each coefficient triple is exact.
// Gaussian-rational sites have zero nonconstant coefficients in both coordinates.
function coefficients(constant, linear = 0, quadratic = 0) {
  return [constant, linear, quadratic];
}

function add(left, right) {
  return left.map((value, index) => value + right[index]);
}

function subtract(left, right) {
  return left.map((value, index) => value - right[index]);
}

function multiply([a, b, c], [d, e, f]) {
  return [
    a * d + 2 * (b * f + c * e),
    a * e + b * d + 2 * c * f,
    a * f + b * e + c * d,
  ];
}

function isRational([, linear, quadratic]) {
  return linear === 0 && quadratic === 0;
}

function rationalSite(x, y) {
  return [coefficients(x), coefficients(y)];
}

function squaredDistance(left, right) {
  const dx = subtract(left[0], right[0]);
  const dy = subtract(left[1], right[1]);
  return add(multiply(dx, dx), multiply(dy, dy));
}

function distanceCounts(points) {
  const counts = new Map();
  for (let i = 0; i < points.length; i++) {
    for (let j = 0; j < i; j++) {
      const key = squaredDistance(points[i], points[j]).join(",");
      counts.set(key, (counts.get(key) ?? 0) + 1);
    }
  }
  return counts;
}

// Compute the perpendicular-bisector reflection with integer numerators.
function movedToAnotherBaseSite(base, first, second) {
  const dx = second[0] - first[0];
  const dy = second[1] - first[1];
  const denominator = dx * dx + dy * dy;
  const offset = dx * (first[0] + second[0]) + dy * (first[1] + second[1]);
  const present = new Set(base.map(point => point.join(",")));
  let moved = 0;
  for (const [x, y] of base) {
    const scale = 2 * (x * dx + y * dy) - offset;
    if (scale === 0) continue;
    const nextX = x * denominator - scale * dx;
    const nextY = y * denominator - scale * dy;
    if (nextX % denominator !== 0 || nextY % denominator !== 0) continue;
    if (present.has([nextX / denominator, nextY / denominator].join(","))) moved++;
  }
  return moved;
}

let state = 132012030;
function random(limit) {
  state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
  return (state >>> 4) % limit;
}

function chooseObserver(base, side, trial) {
  const center = base[random(base.length)];
  if (trial % 3 === 0) {
    // Parameterizing the radius-five circle by the cubic gives exactly one old spoke.
    return [coefficients(center[0] - 3, 4, -2), coefficients(center[1] - 4, 2, 4)];
  }
  if (trial % 3 === 1) {
    let first;
    let second;
    if (trial % 4 === 0) {
      first = base[0];
      second = base[base.length - side];
    } else {
      first = base[random(base.length)];
      do { second = base[random(base.length)]; } while (first === second);
    }
    const dx = second[0] - first[0];
    const dy = second[1] - first[1];
    return [
      coefficients((first[0] + second[0]) / 2, -dy),
      coefficients((first[1] + second[1]) / 2, dx),
    ];
  }
  return [coefficients(random(99), 1), coefficients(random(99), 0, 1)];
}

const results = {
  cases: 0,
  physicalUnorderedEdges: 0,
  spokes: 0,
  oldCase: 0,
  repeatedCase: 0,
  fullyFreshInjective: 0,
  forcedByCanonicalRarity: 0,
  richestReflection: 0,
  leastForcedInequalitySlack: null,
  field: "Q(i) base; observers in Q(i,cuberoot(2)) outside every quadratic extension of Q(i); exact reduced integer coefficients.",
};

for (let side = 3; side <= 12; side++) {
  for (let trial = 0; trial < 65; trial++) {
    const baseSites = [];
    for (let i = 0; i < side; i++) {
      for (let j = 0; j < side; j++) {
        if (trial % 4 === 0 || random(7) > 0) baseSites.push([10 * i, 10 * j]);
      }
    }
    const h = baseSites.length;
    const n = h + 1;
    const base = baseSites.map(([x, y]) => rationalSite(x, y));
    const baseSpectrum = distanceCounts(base).size;
    const observer = chooseObserver(baseSites, side, trial);
    const counts = distanceCounts([...base, observer]);
    const allSpectrum = counts.size;
    const rare = [...counts.values()].filter(count => count <= n).length;

    const rows = new Map();
    let oldHits = 0;
    for (const site of baseSites) {
      const length = squaredDistance(observer, rationalSite(...site));
      if (isRational(length)) oldHits++;
      const key = length.join(",");
      if (!rows.has(key)) rows.set(key, []);
      rows.get(key).push(site);
    }

    const repeated = [...rows.values()].find(group => group.length > 1);
    const fresh = [...rows.keys()].filter(key => !isRational(key.split(",").map(Number))).length;
    if (oldHits > 1 || (oldHits && repeated) || [...rows.values()].some(group => group.length > 2)) {
      throw Error("Outside-quadratic spoke alternatives failed");
    }
    if (allSpectrum < baseSpectrum + fresh) throw Error("Fresh and base spectra overlap");
    if (oldHits) results.oldCase++;
    else if (repeated) results.repeatedCase++;
    else results.fullyFreshInjective++;

    const weight = oldHits || repeated ? 1 : 2;
    if (weight * h > 2 * fresh) throw Error("Relative field gain failed");
    const forced = 2 * rare + n < 2 * baseSpectrum + 2 * h;
    if (repeated) {
      const moved = movedToAnotherBaseSite(baseSites, repeated[0], repeated[1]);
      if (2 * (h - rows.size) !== moved || 2 * (baseSpectrum + h) > 2 * allSpectrum + moved) {
        throw Error("Reflection incidence failed");
      }
      results.richestReflection = Math.max(results.richestReflection, moved);
      if (forced) {
        results.forcedByCanonicalRarity++;
        const slack = 2 * rare + n + moved - 2 * (baseSpectrum + h) - 2;
        if (slack < 0) throw Error("Canonical reflected-site lower bound failed");
        results.leastForcedInequalitySlack = Math.min(results.leastForcedInequalitySlack ?? slack, slack);
      }
    } else if (forced) {
      throw Error("Missing forced base bisector");
    }
    if (2 * allSpectrum + 2 > 2 * rare + n) throw Error("Canonical frequency budget failed");
    results.cases++;
    results.physicalUnorderedEdges += n * (n - 1) / 2;
    results.spokes += h;
  }
}

console.log(JSON.stringify(results, null, 2));
