// node decimal-gap-monoid.mjs
// A relation stores five 5-bit rows, one for each digit pair {i,9-i}.
const classCount = 5;
const classMask = 31;
const allDigits = 31;

function digitClass(digit) {
  return Math.min(digit, 9 - digit);
}

function transitionsForGap(gap) {
  const transitions = new Uint8Array(32);
  for (let mask = 0; mask < 32; mask++) {
    for (let digit = 0; digit < 10; digit++) {
      if (!(mask & (1 << digitClass(digit)))) continue;
      for (let next = 0; next < 10; next++) {
        if (Math.abs(next - digit) === gap) {
          transitions[mask] |= 1 << digitClass(next);
        }
      }
    }
  }
  return transitions;
}

const gapTransitions = Array.from({length: 10}, (_, gap) => transitionsForGap(gap));
const identity = Array.from({length: classCount}, (_, i) => 1 << (6*i))
  .reduce((relation, row) => relation | row, 0);

function append(relation, transitions) {
  let result = 0;
  for (let i = 0; i < classCount; i++) {
    const row = (relation >>> (5*i)) & classMask;
    result |= transitions[row] << (5*i);
  }
  return result;
}

function transitionsForRelation(relation) {
  const transitions = new Uint8Array(32);
  for (let mask = 1; mask < 32; mask++) {
    const lowestBit = mask & -mask;
    const index = 31 - Math.clz32(lowestBit);
    const row = (relation >>> (5*index)) & classMask;
    transitions[mask] = transitions[mask - lowestBit] | row;
  }
  return transitions;
}

function powerSignature(relation) {
  const transitions = transitionsForRelation(relation);
  const exponents = new Map([[identity, 0]]);
  let power = identity;
  for (let n = 1; ; n++) {
    power = append(power, transitions);
    if (exponents.has(power)) {
      const index = exponents.get(power);
      return [index, n - index];
    }
    exponents.set(power, n);
  }
}

function countsByPower() {
  const discovered = new Uint8Array(1 << 25);
  const queue = [identity];
  const histogram = {};
  const periods = {};
  discovered[identity] = 1;
  let maxIndex = 0;

  for (let cursor = 0; cursor < queue.length; cursor++) {
    const relation = queue[cursor];
    for (const generator of gapTransitions) {
      const child = append(relation, generator);
      if (!discovered[child]) {
        discovered[child] = 1;
        queue.push(child);
      }
    }

    const [index, period] = powerSignature(relation);
    const key = [index, period].join(",");
    histogram[key] = (histogram[key] ?? 0) + 1;
    periods[period] = (periods[period] ?? 0) + 1;
    maxIndex = Math.max(maxIndex, index);
    if (index > 11 || 6 % period !== 0) throw Error("power identity failed");
  }
  return {matrixCount:queue.length, maxIndex, periods, histogram};
}

function accepts(word) {
  let mask = allDigits;
  for (const digit of word) mask = gapTransitions[Number(digit)][mask];
  return Number(mask !== 0);
}

const witnesses = [["8","2","8"], ["8","7242","9"], ["8","566262","9"]].map(
  ([prefix, repeated, suffix]) => ({
    prefix, repeated, suffix,
    first18: Array.from({length:18}, (_, k) => accepts(prefix + repeated.repeat(k) + suffix))
  })
);
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}

function denominatorProfile(m, coprimeTo = 1) {
  if (!Number.isSafeInteger(10*m) || m < 1 || m % 2 === 0 || m % 5 === 0) {
    throw Error("expected a positive denominator prime to ten, with 10m exactly representable");
  }
  let order = 1, power = 10 % m;
  if (m !== 1) {
    while (power !== 1) {
      power = 10*power % m;
      order++;
    }
  }

  let maxIndex = 0, multiplier = 1;
  const histogram = {};
  for (let numerator = 0; numerator <= m; numerator++) {
    if (gcd(numerator, coprimeTo) !== 1) continue;
    let remainder = numerator, relation = identity;
    for (let i = 0; i < order; i++) {
      // The endpoint 1 represents the all-nine stream.
      const digit = remainder === m ? 9 : Math.floor(10*remainder / m);
      if (remainder !== m) remainder = 10*remainder % m;
      relation = append(relation, gapTransitions[digit]);
    }
    const [index, period] = powerSignature(relation);
    const key = [index, period].join(",");
    histogram[key] = (histogram[key] ?? 0) + 1;
    maxIndex = Math.max(maxIndex, index);
    multiplier = multiplier / gcd(multiplier,period) * period;
  }
  return {m, coprimeTo, order, maxIndex, multiplier, histogram};
}

const args = process.argv.slice(2);
if (args[0] === "--denominator" && args.length >= 2) {
  const option = args.indexOf("--coprime-to");
  const bound = option < 0 ? args.length : option;
  const condition = option < 0 ? 1 : Number(args[option+1]);
  if (bound < 2 || !Number.isSafeInteger(condition) || condition < 1 ||
      (option >= 0 && option+2 !== args.length)) throw Error("invalid numerator coprimality filter");
  console.log(JSON.stringify(args.slice(1,bound).map(n => denominatorProfile(Number(n),condition)), null, 2));
} else if (args.length === 0) {
  console.log(JSON.stringify({...countsByPower(), witnesses}, null, 2));
} else {
  throw Error("usage: node decimal-gap-monoid.mjs [--denominator m ... [--coprime-to d]]");
}
