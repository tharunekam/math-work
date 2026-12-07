// Run with Node.js. The lowest spatial or temporal index is the least significant bit.
function adjacentSweep(ticks) {
  const width = BigInt(ticks);
  const mask = (1n << width) - 1n;
  const withEndpoint = (mask << 1n) + 1n;
  function integrate(forcing) {
    let result = forcing << 1n;
    for (let shift = 1n; shift <= width; shift *= 2n) {
      result ^= result << shift;
    }
    return result & withEndpoint;
  }

  let histories = [mask << width];
  const parents = [];
  const counts = [];
  while (histories.length > 0) {
    counts.push(histories.length);
    if (histories.length > 32767) throw Error('Predecessor index exceeds Uint16 range');
    const next = new Map();
    const predecessor = new Uint16Array(2 * histories.length);
    for (let index = 0; index < histories.length; index++) {
      const state = histories[index];
      const first = state & mask;
      const second = state >> width;
      const childFirst = integrate(first | second);
      if ((childFirst >> width) !== 0n) continue;
      const childSecond = integrate((childFirst >> 1n) | second) & mask;
      const childZero = childFirst | (childSecond << width);
      for (let bit = 0; bit <= 1; bit++) {
        const child = bit === 0 ? childZero : childZero ^ (mask << width);
        if (next.has(child)) continue;
        predecessor[next.size] = 2 * index + bit;
        next.set(child, next.size);
      }
    }
    if (next.size === 0) break;
    parents.push(predecessor.slice(0, next.size));
    histories = Array.from(next.keys());
  }

  let finalHistory = 0;
  let input = 1n;
  for (let layer = parents.length - 1; layer >= 0; layer--) {
    const edge = parents[layer][finalHistory];
    if (edge % 2 === 1) input |= 1n << BigInt(layer + 1);
    finalHistory = Math.floor(edge / 2);
  }
  return { counts, input };
}

function interleavedSweep(ticks) {
  const width = BigInt(ticks);
  const edge = 1n << (2n * width);
  const firstPositions = (edge - 1n) / 3n;
  const secondPositions = firstPositions << 1n;
  function integratePairs(word) {
    let result = word << 2n;
    for (let shift = 2n; shift <= width; shift *= 2n) {
      result ^= result << shift;
    }
    return result & (2n * edge - 1n);
  }

  let histories = new Set([secondPositions]);
  const counts = [];
  while (histories.size > 0) {
    counts.push(histories.size);
    const children = new Set();
    for (const word of histories) {
      const forcing = (word | (word >> 1n)) & firstPositions;
      const first = integratePairs(forcing);
      if ((first & edge) !== 0n) continue;
      const secondForcing = ((first >> 2n) | (word >> 1n)) & firstPositions;
      const second = integratePairs(secondForcing) & firstPositions;
      const child = first | (second << 1n);
      children.add(child);
      children.add(child ^ secondPositions);
    }
    histories = children;
  }
  return counts;
}

function directSpatialCheck(input, sites, ticks) {
  const mask = (1n << BigInt(sites)) - 1n;
  let first = 0n;
  let second = input;
  for (let t = 0; t < ticks; t++) {
    const nextFirst = (first ^ ((first | second) << 1n)) & mask;
    const nextSecond = (second ^ (nextFirst | (second << 1n))) & mask;
    first = nextFirst;
    second = nextSecond;
  }
  return first;
}

function verify(ticks) {
  const proof = adjacentSweep(ticks);
  const independent = interleavedSweep(ticks);
  if (JSON.stringify(proof.counts) !== JSON.stringify(independent)) {
    throw Error('The two complete reachable-layer lists differ');
  }
  const sites = proof.counts.length;
  const terminal = directSpatialCheck(proof.input, sites, ticks);
  if (terminal !== 0n) throw Error('Direct spatial replay rejected the witness');
  return {
    lag: ticks,
    first_empty: sites,
    last_nonempty: sites - 1,
    peak: Math.max(...proof.counts),
    total: proof.counts.reduce((sum, count) => sum + count, 0),
    witness_lsb0_hex: proof.input.toString(16),
    direct_spatial_final_first_track_hex: terminal.toString(16),
    counts: proof.counts,
  };
}

process.stdout.write(JSON.stringify(verify(1024)) + '\n');
