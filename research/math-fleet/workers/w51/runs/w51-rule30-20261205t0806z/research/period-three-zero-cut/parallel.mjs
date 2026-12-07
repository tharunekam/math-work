function bitSieve(width, lowBits) {
  const rounds = width / 3;
  const laneCount = 2 ** lowBits;
  const laneSize = BigInt(laneCount);
  const all = (1n << laneSize) - 1n;
  const groups = 2 ** (rounds - lowBits);
  const variable = [];
  for (let bit = 0; bit < lowBits; bit++) {
    let plane = 0n;
    for (let i = 0; i < laneCount; i++) {
      if (i & (2 ** bit)) plane |= 1n << BigInt(i);
    }
    variable.push(plane);
  }
  function population(value) {
    let count = 0;
    for (const ch of value.toString(16)) count += [0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(ch,16)];
    return count;
  }
  const histogram = {};
  const cells = Array(rounds + 30).fill(0);
  const extrema = [];
  let largest = -1;
  let masks = 0;
  let lastRound = 0;
  let finalStates = 0;
  for (let group = 0; group < groups; group++) {
    let center = 0n;
    for (let j = width - 1; j >= 0; j--) {
      const bit = Math.floor(j / 3);
      const base = bit < lowBits ? variable[bit] : ((group >> (bit - lowBits)) & 1) ? all : 0n;
      center = (center << laneSize) | (j % 3 === 2 ? all ^ base : base);
    }
    let east = 0n;
    let initial = 0n;
    for (let j = 0; j < width; j++) {
      initial |= (center & all) << (BigInt(j) * laneSize);
      const west = (center >> laneSize) ^ (center | east);
      east = center;
      center = west;
    }
    let grid = initial;
    let live = all;
    let k = 0;
    for (; live !== 0n; k++) {
      if (k >= cells.length) throw Error("proof window exceeded");
      const b0 = grid & all;
      const b1 = (grid >> laneSize) & all;
      const b2 = (grid >> (2n * laneSize)) & all;
      const late = live & (all ^ b1) & (all ^ b0 ^ b2);
      const early = live & b1;
      if (k < rounds && (early || late)) throw Error("temporal reconstruction");
      for (const [losers, delay] of [[early, 3], [late, 4]]) {
        if (!losers) continue;
        const age = 3 * k + delay;
        const size = population(losers);
        histogram[age] = (histogram[age] || 0) + size;
        if (age > largest) {
          largest = age;
          extrema.length = 0;
        }
        if (age === largest) {
          for (let bits = losers; bits; bits &= bits - 1n) {
            const lane = (bits & -bits).toString(2).length - 1;
            let seed = 0n;
            for (let j = 0; j < width; j++) {
              seed |= ((initial >> (BigInt(j) * laneSize + BigInt(lane))) & 1n) << BigInt(j);
            }
            extrema.push({code: group * laneCount + lane, seed: seed.toString()});
          }
        }
      }
      live &= (all ^ b1) & (b0 ^ b2);
      cells[k] += population(live);
      for (let t = 0; t < 3; t++) grid = (grid >> laneSize) ^ (grid | (grid << laneSize));
      masks++;
    }
    lastRound = Math.max(lastRound, k);
    finalStates += laneCount;
  }
  if (Object.values(histogram).reduce((a,b) => a+b,0) !== finalStates) throw Error("lane accounting");
  return {width,lowBits,lanes:laneCount,groups,responseCodes:finalStates,packedTriples:masks,
    survivorsAfter:cells.slice(0,lastRound),
    latest:largest,extrema:extrema.sort((a,b)=>a.code-b.code),lateHistogram:histogram};
}

const result = [6,12,18,24,30,36,42,48,54,60].map(width => bitSieve(width, Math.min(10,width/3)));
console.log(JSON.stringify(result,null,2));
