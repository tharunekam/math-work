// Exhaust a full divisibility period and verify the small-cofactor conditioning.
// Node.js needs no dependencies: node check_actual_collision_probability.js
function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}
function lcm(a, b) {
  return (a / gcd(a, b)) * b;
}
function expect(test, message) {
  if (!test) throw new Error(message);
}

const n = 180;
const s = 18;
const H = 2*n-s;
const cofactors = [4, 3, 2];
const primes = [43, 59, 89];
const periods = cofactors.map((g, i) => g*primes[i]);
const fullPeriod = periods.reduce(lcm, 1);
const smallPeriod = cofactors.reduce(lcm, 1);
const pairs = [[0,1], [0,2], [1,2]];
const totals = [0,0,0,0];
const byResidue = Array.from({length:smallPeriod}, () => [0,0,0,0]);
const observedPairs = [0,0,0];

// Find the first two multiples in each row directly. A row is eligible when
// the first hit is in the window and the second hit lies beyond its end.
for (let start = 0; start < fullPeriod; start++) {
  const hit = periods.map(d => {
    const first = d - (start % d);
    return first <= H && first+d > H ? first : 0;
  });
  let count = 0;
  for (const [edge,[i,j]] of pairs.entries()) {
    if (hit[i] > 0 && hit[i] === hit[j]) {
      observedPairs[edge]++;
      count++;
    }
  }
  totals[count]++;
  byResidue[start % smallPeriod][count]++;
}

function compatibleOffsets(residue, rows) {
  const minimum = Math.min(...rows.map(i => periods[i]));
  let count = 0;
  for (let y = H-minimum+1; y <= minimum; y++) {
    if (rows.every(i => (residue+y) % cofactors[i] === 0)) count++;
  }
  return count;
}

const conditionalTheorems = [];
const residueSize = fullPeriod / smallPeriod;
for (let a = 0; a < smallPeriod; a++) {
  const counts = byResidue[a];
  const pairTotal = pairs.reduce((sum, rows) => {
    const [i,j] = rows;
    return sum + compatibleOffsets(a, rows) * (residueSize / (primes[i]*primes[j]));
  }, 0);
  const triple = compatibleOffsets(a, [0,1,2]) *
    (residueSize / primes.reduce((p, q) => p*q, 1));
  expect(pairTotal === counts[1] + 3*counts[3], "Conditional pair mean mismatch");
  expect(triple === counts[3], "Conditional triple mismatch");
  expect(counts[2] === 0, "Two coincident pairs must have the same unique site");
  conditionalTheorems.push({residue:a, pairOccurrences:pairTotal, tripleOffsets:triple});
}

const predictedPairs = pairs.map(([i,j]) =>
  (2*Math.min(periods[i],periods[j])-H) * (fullPeriod/lcm(periods[i],periods[j])));
expect(observedPairs.every((count,i) => count === predictedPairs[i]), "Unconditional pair mismatch");
expect(totals.reduce((a,b) => a+b, 0) === fullPeriod, "Incomplete enumeration");
expect(String(totals) === "2707956,1558,0,2", "Unexpected full-period distribution");
console.log(JSON.stringify({
  n,s,H,periods,cofactors,primes,fullPeriod,smallPeriod,
  offsetsByNumberOfPairs:totals, individualPairOccurrences:observedPairs,
  offsetsWithCollision:fullPeriod-totals[0],
  pairOccurrences:observedPairs.reduce((a,b) => a+b,0),
  conditionalTheorems
}, null, 2));
