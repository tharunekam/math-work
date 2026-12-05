// Run with Node.js 20 or later. Fibonacci values use exact BigInt arithmetic.
function fibonacciThrough(index) {
  const fib = [0n, 1n];
  while (fib.length <= index) fib.push(fib.at(-1) + fib.at(-2));
  return fib;
}

function leastCutoff(distance) {
  let a = 0n;
  let b = 1n;
  let index = 0;
  while (a <= BigInt(distance)) {
    [a, b] = [b, a + b];
    index++;
  }
  return Math.max(6, index + 3);
}

function shifts(cutoff) {
  const fib = fibonacciThrough(2 * cutoff);
  const indexOf = new Map();
  for (let s = 2; s <= 2 * cutoff; s++) {
    for (let t = 2; t <= cutoff; t++) {
      if (s % 3 === 0 && t % 3 === 0) continue;
      const value = fib[s] + fib[t] ** 2n;
      if (!indexOf.has(value)) indexOf.set(value, [s, t]);
    }
  }
  const sorted = [...indexOf.keys()].sort((x, y) => x < y ? -1 : x > y ? 1 : 0);
  return { fib, sorted, indexOf };
}

function boundedDifferences(sorted, horizon) {
  if (!Number.isSafeInteger(horizon)) throw new RangeError("unsafe distance horizon");
  const bound = BigInt(horizon);
  const result = new Set();
  for (let i = 0; i < sorted.length; i++) {
    for (let j = i + 1; j < sorted.length; j++) {
      const difference = sorted[j] - sorted[i];
      if (difference > bound) break;
      result.add(Number(difference));
    }
  }
  return result;
}

function longestMissingInterval(distances, horizon) {
  const boundaries = [0, ...[...distances].sort((x, y) => x - y), horizon + 1];
  let best = [1, 0];
  for (let i = 1; i < boundaries.length; i++) {
    const lower = boundaries[i - 1] + 1;
    const upper = boundaries[i] - 1;
    if (upper - lower > best[1] - best[0]) best = [lower, upper];
  }
  return best;
}

function leastSteps(maxD, maxL) {
  const H = maxD * maxL;
  const K = leastCutoff(H);
  const { sorted } = shifts(K);
  const distances = boundedDifferences(sorted, H);
  const changes = [];
  let covered = 0;
  for (let step = 1; step <= maxD && covered < maxL; step++) {
    let k = 1;
    while (k <= maxL && !distances.has(k * step)) k++;
    const guaranteed = k - 1;
    if (guaranteed > covered) {
      changes.push({
        minLength: covered + 2,
        maxLength: guaranteed + 1,
        leastStep: step,
        firstFail: k <= maxL ? k * step : null,
      });
      covered = guaranteed;
    }
  }
  return {
    maxD, maxL, H, K, distinctShifts: sorted.length, attained: distances.size,
    longestMissingThroughH: longestMissingInterval(distances, H), changes, covered,
  };
}

function firstMultiple(m, K) {
  const { fib, sorted, indexOf } = shifts(K);
  const previous = new Map();
  let best;
  let witnesses;
  for (const end of sorted) {
    const residue = Number(end % BigInt(m));
    const start = previous.get(residue);
    if (start !== undefined && (best === undefined || end - start < best)) {
      best = end - start;
      witnesses = [indexOf.get(start), indexOf.get(end), String(start), String(end)];
    }
    previous.set(residue, end);
  }
  if (best === undefined) throw new Error("no repeated residue");
  return {
    m, K, distinct: sorted.length, min: String(best), k: String(best / BigInt(m)),
    wit: witnesses, cutoff: String(fib[K - 3]), global: best < fib[K - 3],
  };
}

const recordScan = leastSteps(150000, 65535);
const exactLast = firstMultiple(33655, 52);
if (recordScan.covered !== 65535 || recordScan.changes.at(-1).leastStep !== 33655 ||
    !exactLast.global || exactLast.k !== "154368") {
  throw new Error("unexpected minimum or cutoff");
}
console.log(JSON.stringify({ recordScan, exactLast }, null, 2));
