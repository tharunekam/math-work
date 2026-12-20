'use strict';

function analyze(lag, observations, stateLimit = 250000) {
  if (!Number.isInteger(lag) || lag < 1 || !Number.isInteger(observations) || observations < 1) {
    throw new RangeError('lag and observation count must be positive integers');
  }
  const horizon = observations * lag;
  const mask = (1n << BigInt(horizon)) - 1n;
  let ends = 0n;
  for (let k = 1; k <= observations; ++k) ends |= 1n << BigInt(k * lag - 1);

  function inclusiveParity(word) {
    for (let shift = 1; shift < horizon; shift *= 2) {
      word = (word ^ (word << BigInt(shift))) & mask;
    }
    return word;
  }

  const entries = [];
  const known = new Map();
  function intern(g, b) {
    const key = (g << BigInt(horizon)) | b;
    if (known.has(key)) return known.get(key);
    if (entries.length >= stateLimit) throw new RangeError('state limit reached');
    const index = entries.length;
    known.set(key, index);
    entries.push({ g, b, out: [] });
    return index;
  }

  intern(mask, mask);
  for (let index = 0; index < entries.length; ++index) {
    const state = entries[index];
    const nextA = inclusiveParity(state.g);
    if ((nextA & ends) !== 0n) continue;
    const a = (nextA << 1n) & mask;
    const b0 = (inclusiveParity(nextA | state.b) << 1n) & mask;
    for (const b of [b0, b0 ^ mask]) state.out.push(intern(a | b, b));
  }

  const incoming = new Int32Array(entries.length);
  for (const {out} of entries) for (const j of out) ++incoming[j];
  const order = [];
  for (let j = 0; j < entries.length; ++j) if (!incoming[j]) order.push(j);
  const distance = new Uint32Array(entries.length);
  distance[0] = 1;
  let maxWidth = 0;
  for (let pos = 0; pos < order.length; ++pos) {
    const j = order[pos];
    maxWidth = Math.max(maxWidth, distance[j]);
    for (const k of entries[j].out) {
      distance[k] = Math.max(distance[k], distance[j] + 1);
      if (!--incoming[k]) order.push(k);
    }
  }
  const periodicWitness = order.length < entries.length;
  let uniqueRay = null;
  if (periodicWitness) {
    const reverse = entries.map(() => []);
    const remaining = entries.map(({out}) => out.length);
    const dead = [];
    for (let j = 0; j < entries.length; ++j) {
      if (!remaining[j]) dead.push(j);
      for (const k of entries[j].out) reverse[k].push(j);
    }
    for (let pos = 0; pos < dead.length; ++pos) {
      for (const j of reverse[dead[pos]]) if (!--remaining[j]) dead.push(j);
    }
    const at = new Map();
    const bits = [];
    let j = 0;
    while (remaining[j] === 1 && !at.has(j)) {
      at.set(j, bits.length);
      const which = remaining[entries[j].out[0]] ? 0 : 1;
      bits.push(which);
      j = entries[j].out[which];
    }
    if (at.has(j)) uniqueRay = {
      prefix: '1' + bits.slice(0, at.get(j)).join(''),
      repeat: bits.slice(at.get(j)).join('') };
  }
  return { lag, observations, reachable: entries.length,
    continuing: entries.filter(state => state.out.length !== 0).length,
    periodicWitness, uniqueRay, firstImpossibleWidth: periodicWitness ? null : maxWidth + 1 };
}

module.exports = {analyze};
