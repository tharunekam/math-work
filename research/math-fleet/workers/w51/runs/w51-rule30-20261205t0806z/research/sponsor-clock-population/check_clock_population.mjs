import {strict as assert} from "node:assert";

const seeds = [0n, 1n, 2n, 3n, 4n, 5n, 15n, 31n, 32n, 47n, 112n, 176n,
  1891n, 28998n, 3793493n, 144919n];
const horizon = 128;

function observeGate(seed) {
  let row = seed;
  const gate = [];
  for (let s = 0; s <= horizon; s++) {
    const oddRow = ((row << 1n) | 1n) ^ (row | (row >> 1n));
    gate.push(Number(oddRow & 1n));
    row = (oddRow << 1n) ^ (oddRow | (oddRow >> 1n));
  }
  return gate;
}

// Encode a temporal column with the time-zero sample in its least significant bit.
function reconstructWest(gate) {
  let previous = 0n;
  let column = 0n;
  for (let t = 0; t <= horizon; t++) {
    if (t % 2 === 0 || !gate[(t - 1) / 2]) column |= 1n << BigInt(t);
  }
  const cells = [0];
  const population = [0];
  for (let depth = 1; depth <= horizon; depth++) {
    cells.push(Number(column & 1n));
    population.push(population[depth - 1] + cells[depth]);
    [previous, column] = [column, (column >> 1n) ^ (column | previous)];
  }
  return {cells, population};
}

// Use usual whole-line forward evolution as an independent check on both observations.
function checkPhysical(seed, cells, gate) {
  const origin = BigInt(horizon + 3);
  let row = (1n << origin) | (seed << (origin + 1n));
  for (let j = 1; j <= horizon; j++) {
    if (cells[j]) row |= 1n << (origin - BigInt(j));
  }
  for (let t = 0; t <= horizon; t++) {
    assert.equal(Number((row >> origin) & 1n), t % 2 === 0 ? 1 : 0);
    if (t % 2 === 1) assert.equal(Number((row >> (origin + 1n)) & 1n), gate[(t - 1) / 2]);
    row = (row << 1n) ^ (row | (row >> 1n));
  }
}

function agreesWithClock(gate, start, period, h) {
  for (let s = start; 2 * (s + period) + 1 < h; s++) {
    if (gate[s + period] !== gate[s]) return false;
  }
  return true;
}

const report = {
  horizon, western_reconstruction: "successive adjacent temporal columns",
  physical_check: "independent whole-line rule 30", physicalReadings: 0,
  gatesTested: 0, clockWindows: 0, positiveFloors: 0, deadlineComparisons: 0, results: []
};
for (const seed of seeds) {
  const gate = observeGate(seed);
  const {cells, population} = reconstructWest(gate);
  checkPhysical(seed, cells, gate);
  report.physicalReadings += horizon + 1;
  let localPositive = 0;
  for (let start = 0; start <= 12; start++) {
    for (let period = 1; period <= 10; period++) {
      const width = 4 * (start + period);
      for (let h = 1; h <= horizon; h++) {
        report.gatesTested++;
        const clock = agreesWithClock(gate, start, period, h);
        if (clock) {
          report.clockWindows++;
          assert(Math.floor(h / width) <= population[h]);
          if (h >= width) {
            report.positiveFloors++;
            localPositive++;
          }
          for (let d = 0; d + width <= h; d++) assert(population[d] < population[d + width]);
        }
        if (width * (population[h] + 1) <= h) {
          report.deadlineComparisons++;
          assert.equal(clock, false);
        }
      }
    }
  }
  report.results.push({eastern_seed: seed.toString(), west_population_at_128: population[horizon],
    nonzero_clock_floors: localPositive});
}
console.log(JSON.stringify(report, null, 2));
