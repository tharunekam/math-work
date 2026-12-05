function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) {
    [a, b] = [b, a % b];
  }
  return a;
}

// Offsets in this search are relative to the first missing absolute rank j.
function firstMissing(period, j, depth, freezeShort = false) {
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
    if (!boundCache.has(value)) boundCache.set(value, new Map());
    const byPosition = boundCache.get(value);
    const key = [offset, floor, distinguished].join("/");
    if (byPosition.has(key)) return byPosition.get(key);
    let jump = Math.max(1, floor - offset);
    if (jump % 2 === 0) jump++;
    while (offset + jump <= depth) {
      const rank = offset + jump;
      if (!(freezeShort && offset === 2 - j) && !(distinguished && rank === 0) && allowed(extension(value, jump))) break;
      jump += 2;
    }
    const limit = 2n * weight(offset + jump);
    byPosition.set(key, limit);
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
      if (freezeShort && endpoint.offset === 2 - j) continue;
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
  const period0 = 1260;
  const residues = [];
  let initialNodes = 0;
  for (let j = 13; j < 13 + 2 * period0; j++) {
    const trial = firstMissing(period0, j, 48);
    initialNodes += trial.nodes;
    if (trial.reached) residues.push(j % (2 * period0));
  }
  const reducedResidues = new Set(residues);
  const excluded = [];
  for (const b of [13]) {
    const target = 20160;
    const periodDivisor = 315 * 2**b;
    const spacing = 2**(b + 1);
    let candidates = [];
    for (let j = 13; j <= target; j++) {
      if (reducedResidues.has(j % (2 * period0))) candidates.push(j);
    }
    const stages = [];
    for (const [period, depth] of [[2520, 24], [5040, 24], [10080, 24], [10080, 48], [40320, 72]]) {
      if (periodDivisor % period !== 0) throw new Error("invalid period");
      const rows = candidates.map(j => {
        const firstAllowedShortRank = 1 + spacing * Math.ceil((j - 1) / spacing);
        const frozen = firstAllowedShortRank > j + depth;
        const representative = 13 + (j - 13) % (2 * period);
        return { j, frozen, ...firstMissing(period, representative, depth, frozen) };
      });
      stages.push({ period, depth, rows });
      candidates = rows.filter(row => row.reached).map(row => row.j);
      if (!candidates.length) break;
    }
    excluded.push({ b, target, stages, remaining: candidates });
  }
  return { period0, initialNodes, residues, excluded };
}

console.log(JSON.stringify(replay(), null, 2));
