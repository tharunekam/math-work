// Independently encode each marked path as one integer; visit all nonempty subsets.
const coordinateBias = 42;
const coordinateRadix = 85;
const processed = new Map();

function encodeCarry(u, v, linear, square) {
  if (Math.abs(u) > coordinateBias || Math.abs(v) > coordinateBias) {
    throw new Error("Carry does not fit the fixed storage format");
  }
  return (((u + coordinateBias) * coordinateRadix + v + coordinateBias) * 3 + linear) * 25 + square;
}

function decodeCarry(code) {
  const square = code % 25;
  const rest = Math.floor(code / 25);
  const linear = rest % 3;
  const coordinates = Math.floor(rest / 3);
  return [Math.floor(coordinates / coordinateRadix) - coordinateBias,
          coordinates % coordinateRadix - coordinateBias, linear, square];
}

// Square states 1..6 just chose the high mark, 7..12 must mark this column,
// and 13..18 have finished. Each range preserves t modulo six.
function nextCarries(code, phase, digit) {
  const cacheKey = 2 * (12 * code + phase) + digit;
  if (processed.has(cacheKey)) return processed.get(cacheKey);
  const [u, v, linear, square] = decodeCarry(code);
  const linearChoices = linear === 0
    ? [[0, 0], [phase % 3 === 0 ? 1 : 2, 5]]
    : [[linear, 0]];
  let squareChoices;
  if (square === 0) {
    squareChoices = [[0, 0]];
    if (phase % 2) squareChoices.push([1 + (phase - 1) / 2, 1]);
  } else if (square <= 6) {
    squareChoices = [[square + 6, 0]];
  } else if (square <= 12) {
    squareChoices = [[square + 6, 1]];
  } else {
    squareChoices = [[square, 0]];
  }
  const result = [];
  for (const [nextLinear, linearWeight] of linearChoices) {
    for (const [nextSquare, squareWeight] of squareChoices) {
      const w = u + v + 5 * digit - linearWeight - squareWeight;
      if ((w >= 17 && u >= 17) || (w <= -17 && u <= -17)) continue;
      result.push(encodeCarry(w, u, nextLinear, nextSquare));
    }
  }
  processed.set(cacheKey, result);
  return result;
}

function terminalRun(carries, tag) {
  let hits = 0;
  let oddFibonacciSquare = false;
  for (const code of carries) {
    const [u, v, linear, square] = decodeCarry(code);
    if (square < 13) continue;
    const k = square - 13;
    const endpoint = u + v + (k % 2 === 0 ? 2 : -2);
    if (linear === 0) {
      if (k % 3 !== 0 && endpoint === 0) oddFibonacciSquare = true;
    } else if ((linear === 2 || k % 3 !== 0) &&
               endpoint <= 0 && endpoint >= -30 && endpoint % 5 === 0) {
      hits |= 1 << (-endpoint / 5);
    }
  }
  let run = 0;
  while ((hits >> run) & 1) run++;
  const smallValue = [0, 1, 2, 3, 3, 4, 5, 5, 5][tag];
  const four = [2, 3, 4].includes(smallValue) || (smallValue === 5 && oddFibonacciSquare);
  if ((run >= 4) !== four || (run >= 5) !== [2, 3].includes(smallValue) ||
      (run >= 6) !== (smallValue === 2) || run >= 7) {
    throw new Error("Terminal classification disagrees with arithmetic prediction");
  }
  return run;
}

const known = new Set();
const queue = [];
const histogram = Array(8).fill(0);
let peak = 0;
let edges = 0;
function enqueue(phase, tag, subset) {
  if (subset.size === 0) return;
  const carries = [...subset].sort((a, b) => a - b);
  const key = [phase, tag, ...carries].join(",");
  if (known.has(key)) return;
  known.add(key);
  queue.push({phase, tag, carries});
  peak = Math.max(peak, carries.length);
}

enqueue(0, 0, new Set([encodeCarry(0, 0, 0, 0)]));
for (let row = 0; row < queue.length; row++) {
  const {phase, tag, carries} = queue[row];
  if (phase === 1) histogram[terminalRun(carries, tag)]++;
  for (const digit of [0, 1]) {
    const next = new Set();
    for (const carry of carries) {
      for (const target of nextCarries(carry, phase, digit)) next.add(target);
    }
    enqueue((phase + 11) % 12, Math.min(8, 2 * tag + digit), next);
    edges++;
  }
}
console.log(JSON.stringify({
  nonempty_states: queue.length,
  transitions_from_nonempty_states: edges,
  maximum_subset_size: peak,
  terminal_live_states_by_run_length: histogram,
  distinct_cached_single_path_steps: processed.size,
  counterexamples_to_classification: 0
}, null, 2));
