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

    const transitions = transitionsForRelation(relation);
    const exponents = new Map([[identity, 0]]);
    let power = identity;
    for (let n = 1; ; n++) {
      power = append(power, transitions);
      if (exponents.has(power)) {
        const index = exponents.get(power);
        const period = n - index;
        const key = [index, period].join(",");
        histogram[key] = (histogram[key] ?? 0) + 1;
        periods[period] = (periods[period] ?? 0) + 1;
        maxIndex = Math.max(maxIndex, index);
        if (index > 11 || 6 % period !== 0) throw Error("power identity failed");
        break;
      }
      exponents.set(power, n);
    }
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
console.log(JSON.stringify({...countsByPower(), witnesses}, null, 2));
