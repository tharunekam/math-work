// Lower bounds for the number of compatible positions in the balanced four-role sample.
// Floating-point estimates select which integer certificate to try.
const chooseCache = new Map();
const occupiedCache = new Map();
const capacityCache = new Map();
const tiltCache = new Map();
const logFactorial = [0];
for (let n = 1; n <= 20000; n++) {
  logFactorial.push(logFactorial[n - 1] + Math.log(n));
}

function choose(n, k) {
  if (k < 0 || k > n) return 0n;
  k = Math.min(k, n - k);
  const key = n * 512 + k;
  if (k >= 512) throw new Error("Binomial cache index out of range");
  if (chooseCache.has(key)) return chooseCache.get(key);
  let value = 1n;
  for (let i = 1; i <= k; i++) {
    value = value * BigInt(n - i + 1) / BigInt(i);
  }
  chooseCache.set(key, value);
  return value;
}

function logChoose(n, k) {
  if (k < 0 || k > n) return -Infinity;
  return logFactorial[n] - logFactorial[k] - logFactorial[n - k];
}

function ontoCounts(f, r) {
  const key = f * 256 + r;
  if (occupiedCache.has(key)) return occupiedCache.get(key);
  const counts = [];
  const minimum = Math.ceil(r / f);
  for (let u = 0; u <= r; u++) {
    let value = choose(f * u, r);
    for (let j = minimum; j < u; j++) {
      value -= choose(u, j) * counts[j];
    }
    if (value < 0n) throw new Error("Negative occupancy count");
    counts.push(value);
  }
  occupiedCache.set(key, counts);
  return counts;
}

function trialTilt(f, s, r) {
  const key = (f * 256 + s) * 256 + r;
  if (tiltCache.has(key)) return tiltCache.get(key);
  let left = 0.0000001;
  let right = 20;
  for (let i = 0; i < 35; i++) {
    const x = (left + right) / 2;
    const mean = f * x * (1+x)**(f-1) / ((1+x)**f - 1);
    if (mean < 4*r/s) left = x;
    else right = x;
  }
  const x = (left + right) / 2;
  const result = [x, (1+x)**f-1];
  tiltCache.set(key, result);
  return result;
}

function weightedBound(q, f, s, r, denominatorLog) {
  if (4*r < s) return null;
  const [x, z] = trialTilt(f, s, r);
  const trialWeight = Math.min(1, s / ((4*q-s)*z));
  const bits = Math.min(24, Math.max(0, Math.round(-Math.log2(trialWeight))));
  const weight = 2**(-bits);
  const estimate = 4*q*Math.log1p(weight*z) - 4*r*Math.log(x)
    - s*Math.log(weight) - denominatorLog;
  if (estimate > Math.log(f*q) + 17) return null;

  const counts = ontoCounts(f, r);
  let weightedCount = 0n;
  for (let u = Math.ceil(r/f); u <= Math.min(q,r); u++) {
    weightedCount += (counts[u] * choose(q,u)) << BigInt(bits*(r-u));
  }
  const denominator = choose(f*q,r)**3n << BigInt(bits*(4*r-s));
  return [weightedCount**4n, denominator];
}

export function capacity(q, s, r) {
  if (q < 2 || s >= 256 || r >= 256 || r < 1 || 4*q <= s) {
    throw new Error("Capacity parameters outside the checked range");
  }
  const key = (q * 256 + s) * 256 + r;
  if (capacityCache.has(key)) return capacityCache.get(key);
  let best = 0;
  for (let f = 8; f >= 1; f--) {
    const positions = f*q;
    if (positions < r || positions <= best) continue;
    const p = (f-1)/(positions-1);
    const conflictEstimate = positions*(positions-1)/2 * (2*p-p*p)**2;
    if (positions - Math.floor(conflictEstimate) <= best) continue;

    const block = Math.floor(s/4);
    const extra = s%4;
    const denominatorLog = 3*logChoose(positions,r);
    const estimate = logChoose(4*q,s) + (4-extra)*logChoose(f*block,r)
      + (extra ? extra*logChoose(f*(block+1),r) : 0) - denominatorLog;
    let dense;
    if (estimate < Math.log(positions) + 2) {
      const numerator = choose(4*q,s) * choose(f*block,r)**BigInt(4-extra)
        * choose(f*(block+1),r)**BigInt(extra);
      dense = [numerator, choose(positions,r)**3n];
    } else if (f === 1) {
      if (4*r > s) best = Math.max(best,positions);
      continue;
    } else {
      dense = weightedBound(q,f,s,r,denominatorLog);
      if (dense === null) continue;
    }

    const [numerator, denominator] = dense;
    if (numerator > BigInt(positions)*denominator) continue;
    const pairDenom = BigInt(positions-1)**4n;
    const cross = BigInt(2*(f-1)*(positions-1)-(f-1)**2);
    const pairNumer = BigInt(positions*(positions-1)/2) * cross**2n;
    const loss = (numerator*pairDenom + pairNumer*denominator) / (denominator*pairDenom);
    best = Math.max(best, positions - Number(loss));
    if (best >= 6*q+5) break;
  }
  capacityCache.set(key,best);
  return best;
}

export function trimChooseCache() {
  if (chooseCache.size > 200000) chooseCache.clear();
}
