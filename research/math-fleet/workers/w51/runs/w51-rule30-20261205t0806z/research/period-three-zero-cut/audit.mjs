import assert from "node:assert/strict";

function nextRow(black, row) {
  return (row >> 1n) ^ (row | (row << 1n) | BigInt(black));
}

function threeWhiteSteps(row) {
  return nextRow(false, nextRow(false, nextRow(false, row)));
}

function stays(row) {
  const residue = row % 8n;
  return residue === 1n || residue === 4n;
}

function exitDelay(row) {
  const residue = row % 8n;
  return residue === 0n || residue === 5n ? 4 : 3;
}

function firstForcedHit(seed) {
  let row = seed;
  for (let t = 0; t < 300; t++) {
    const black = t % 3 !== 2;
    const next = (t + 1) % 3 !== 2;
    if (black && Boolean(row & 1n) === next) return t;
    row = nextRow(black, row);
  }
  throw new Error("The finite forced check exceeded its declared horizon");
}

// A wall and a center trace determine each next western column by left
// permutivity. Bit zero of that column belongs to the time-zero row.
function recoverSeed(response, width) {
  let east = 0n;
  let center = response;
  let initial = 0n;
  for (let j = 0; j < width; j++) {
    initial |= (center & 1n) << BigInt(j);
    const west = (center >> 1n) ^ (center | east);
    east = center;
    center = west;
  }
  return initial;
}

function histogram(width) {
  assert.equal(width % 3, 0);
  const rounds = width / 3;
  assert(1 <= rounds && rounds <= 24);
  const counts = new Map();
  function add(age, amount = 1n) {
    counts.set(age, (counts.get(age) || 0n) + amount);
  }

  // k good triples give 2^k response prefixes. Each fixed choice of
  // the next three-bit observation block has the same number of lifts
  // through width, by triangular invertibility.
  for (let k = 0; k < rounds; k++) {
    const mass = 1n << BigInt(k + width - 3 * k - 3);
    add(3 * k + 3, 4n * mass);
    add(3 * k + 4, 2n * mass);
  }

  let response = 0n;
  for (let k = 0; k < rounds; k++) response |= 4n << BigInt(3 * k);
  let maximum = -1;
  let multiplicity = 0;
  let firstMaximum = null;
  let forcedChecks = 0;
  let freeTriples = 0;
  let maximumTriples = 0;
  let checksum = 0n;
  for (let index = 0; index < 2 ** rounds; index++) {
    // Walking in Gray order changes exactly one of the bb(!b) blocks.
    if (index > 0) {
      const bit = 31 - Math.clz32(index & -index);
      response ^= 7n << BigInt(3 * bit);
    }
    const seed = recoverSeed(response, width);
    assert(seed < (1n << BigInt(width)));
    checksum ^= seed;
    let row = seed;
    let k = 0;
    while (stays(row)) {
      row = threeWhiteSteps(row);
      if (++k > 5000) throw new Error("The finite white-wall check exceeded its horizon");
    }
    assert(k >= rounds);
    freeTriples += k;
    maximumTriples = Math.max(maximumTriples, k);
    const age = 3 * k + exitDelay(row);
    add(age);
    if (age > maximum) {
      maximum = age;
      firstMaximum = seed;
      multiplicity = 1;
    } else if (age === maximum) {
      if (seed < firstMaximum) firstMaximum = seed;
      multiplicity++;
    }
    if (index < 65 || index % 8191 === 0) {
      assert.equal(firstForcedHit(4n * seed), age);
      forcedChecks++;
    }
  }
  assert.equal([...counts.values()].reduce((a, b) => a + b, 0n), 1n << BigInt(width));
  return {
    width, rounds, initialCodes: 2 ** rounds,
    automaticEarlySeeds: ((1n << BigInt(width)) - BigInt(2 ** rounds)).toString(),
    zeroTriples: freeTriples, originalForcedChecks: forcedChecks,
    maximumFirstHit: maximum, maximumMultiplicity: multiplicity,
    firstExtremalSeed: firstMaximum.toString(), originalFirstSeed: (4n * firstMaximum).toString(),
    survivorSeedXor: checksum.toString(16), maxTriples: maximumTriples,
    histogram: Object.fromEntries([...counts].map(([age, count]) => [age, count.toString()])),
  };
}

function physicalAudit() {
  const seeds = Array.from({length: 65536}, (_, i) => BigInt(i));
  let state = 1357895246n;
  for (let i = 0; i < 257; i++) {
    state = (state * 6364136223846793005n + 1442695040888963407n) & ((1n << 286n) - 1n);
    seeds.push(state | (1n << BigInt(161 + i % 124)));
  }
  const residueTable = Array(8);
  let returning = 0;
  let scalarSeeds = 0;
  let individualUpdates = 0;
  let maxScalarAge = 0;

  // This implementation uses a Boolean per physical cell. Missing high
  // sites are white and the east neighbor of site zero is the driver.
  function scalar(seed) {
    let sites = seed.toString(2).split("").reverse().map(bit => bit === "1");
    for (let t = 0; t < 500; t++) {
      const black = t % 3 !== 2;
      const nextBlack = (t + 1) % 3 !== 2;
      if (black && sites[0] === nextBlack) return t;
      const next = new Array(sites.length + 1);
      for (let j = 0; j < next.length; j++) {
        const east = j === 0 ? black : Boolean(sites[j - 1]);
        next[j] = Boolean(sites[j + 1]) !== (Boolean(sites[j]) || east);
      }
      individualUpdates += next.length;
      sites = next;
    }
    throw new Error("The scalar physical check exceeded its declared horizon");
  }

  for (const seed of seeds) {
    const residue = Number(seed % 8n);
    const forced = nextRow(false, nextRow(true, nextRow(true, 4n * seed)));
    const low = Number(forced % 4n);
    if (residueTable[residue] !== undefined) assert.equal(low, residueTable[residue]);
    residueTable[residue] = low;
    assert.equal(stays(seed), low === 0);
    if (low === 0) {
      assert.equal(forced, 4n * threeWhiteSteps(seed));
      returning++;
    }
    if (seed < 8192n || seed > 65536n) {
      let row = seed;
      let k = 0;
      while (stays(row)) {
        row = threeWhiteSteps(row);
        k++;
      }
      const age = 3 * k + exitDelay(row);
      assert.equal(scalar(4n * seed), age);
      scalarSeeds++;
      maxScalarAge = Math.max(maxScalarAge, age);
    }
  }
  return {inputs: seeds.length, wideSeeds: 257, returning, residueTable,
    scalarSeeds, individualUpdates, maxScalarAge};
}

function exhaustiveForced(width) {
  const counts = new Map();
  for (let seed = 0; seed < 2 ** width; seed++) {
    const age = firstForcedHit(4n * BigInt(seed));
    counts.set(age, (counts.get(age) || 0) + 1);
  }
  return Object.fromEntries([...counts].map(([age, count]) => [age, String(count)]));
}

const censuses = [6, 12, 18, 24, 30, 36, 42, 48, 54, 60].map(histogram);
const physical = physicalAudit();
const cross = {};
for (const width of [6, 12, 18]) {
  cross[width] = exhaustiveForced(width);
  assert.deepEqual(cross[width], censuses.find(row => row.width === width).histogram);
}
console.log(JSON.stringify({physical, censuses, cross}, null, 2));
