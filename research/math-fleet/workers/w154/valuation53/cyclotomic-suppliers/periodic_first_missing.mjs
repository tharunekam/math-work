function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) {
    [a, b] = [b, a % b];
  }
  return a;
}

// Offsets in this search are relative to the first missing absolute rank j.
function firstMissing(period, j, depth) {
  if (!Number.isSafeInteger(period) || period < 2 || j < 13 || depth < 1) {
    throw new Error("invalid domain");
  }
  const cycle = 2 * period;
  const modulus = (1n << BigInt(cycle)) - 1n;
  const scale = 3n << BigInt(depth + 2);
  const weight = (offset) => scale >> BigInt(offset);
  const admissible = new Map();
  const boundCache = new Map();

  function allowed(value) {
    if (!admissible.has(value)) {
      admissible.set(value, gcd(value, modulus) === 1n);
    }
    return admissible.get(value);
  }

  function extension(value, jump) {
    return ((value << BigInt(jump % cycle)) - 1n) % modulus;
  }

  function terminal(offset) {
    const rank = j + offset;
    if (rank % 2 === 0 || gcd(BigInt(rank - 2), BigInt(period)) !== 1n) {
      return null;
    }
    // Since rank-2 is odd and coprime to period, 2^(rank-2)-1 is
    // coprime to 2^(2*period)-1 by the standard power gcd identity.
    return ((1n << BigInt((rank - 2) % cycle)) - 1n) % modulus;
  }

  function continuation(endpoint, floor) {
    const { offset, value, distinguished } = endpoint;
    const key = [offset, value, floor, distinguished].join("/");
    if (boundCache.has(key)) return boundCache.get(key);
    let jump = Math.max(1, floor - offset);
    if (jump % 2 === 0) jump++;
    while (offset + jump <= depth) {
      const rank = offset + jump;
      if (!(distinguished && rank === 0) && allowed(extension(value, jump))) break;
      jump += 2;
    }
    const limit = 2n * weight(offset + jump);
    boundCache.set(key, limit);
    return limit;
  }

  let firstUnseen = depth + 1;
  if ((j + firstUnseen) % 2 === 0) firstUnseen++;
  const rest = Array(depth + 2).fill(0n);
  const terminals = Array(depth + 1);
  const divisor = 3n << BigInt(firstUnseen);
  if (8n * scale % divisor !== 0n) throw new Error("inexact tail");
  rest[depth + 1] = 8n * scale / divisor;
  for (let offset = depth; offset >= 0; offset--) {
    const value = terminal(offset);
    terminals[offset] = value;
    rest[offset] = rest[offset + 1];
    if (value !== null) {
      const endpoint = { offset, value, distinguished: false };
      rest[offset] += weight(offset) + continuation(endpoint, offset + 1);
    }
  }

  let nodes = 0;
  function visit(offset, endpoints, deficit) {
    nodes++;
    if (deficit <= 0n) return false;
    let capacity = rest[offset];
    for (const endpoint of endpoints) capacity += continuation(endpoint, offset);
    if (capacity < deficit) return false;
    if (offset > depth) return true;

    const choices = [];
    for (const [i, endpoint] of endpoints.entries()) {
      const jump = offset - endpoint.offset;
      if (jump % 2 === 0 || (endpoint.distinguished && offset === 0)) continue;
      const value = extension(endpoint.value, jump);
      if (allowed(value)) choices.push([i, value]);
    }
    if (terminals[offset] !== null) choices.push([endpoints.length, terminals[offset]]);
    function subsets(index, next, missing) {
      if (index === choices.length) return visit(offset + 1, next, missing);
      if (subsets(index + 1, next, missing)) return true;
      const [which, value] = choices[index];
      const following = next.slice();
      following[which] = { offset, value, distinguished: false };
      return subsets(index + 1, following, missing - weight(offset));
    }
    // Equal residues can belong to distinct actual primes. Keep all choices.
    return subsets(0, endpoints, deficit);
  }

  const reached = visit(0, [
    { offset: 2-j, value: -2n, distinguished: false },
    { offset: -1, value: 1n, distinguished: true }
  ], 2n * scale);
  return { reached, nodes };
}

function replay() {
  const initialPeriod = 1260;
  const initialDepth = 48;
  let nodes = 0;
  const survivors = [];
  for (let j = 13; j < 13 + 2 * initialPeriod; j++) {
    const trial = firstMissing(initialPeriod, j, initialDepth);
    nodes += trial.nodes;
    if (trial.reached) survivors.push(j);
  }
  const base = { period: initialPeriod, depth: initialDepth, nodes, survivors };
  const residues = new Set(survivors.map(j => j % (2 * initialPeriod)));
  const excluded = [];
  for (const valuation of [9, 10]) {
    const target = 4 * 2**valuation + 1;
    const knownDivisor = 315 * 2**valuation;
    let candidates = [];
    for (let j = 13; j <= target; j++) {
      if (residues.has(j % (2 * initialPeriod))) candidates.push(j);
    }
    const stages = [];
    for (const period of [2520, 5040, 10080]) {
      if (knownDivisor % period !== 0) throw new Error("invalid period");
      const trials = candidates.map(j => ({ j, ...firstMissing(period, j, 24) }));
      stages.push({ period, depth: 24, trials });
      candidates = trials.filter(row => row.reached).map(row => row.j);
      if (candidates.length === 0) break;
    }
    if (candidates.length !== 0) throw new Error("first omission remains possible");
    excluded.push({ valuation, target, stages });
  }
  return { base, excluded };
}

console.log(JSON.stringify(replay(), null, 2));
