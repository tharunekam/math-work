function rotated(width, word, lowBits) {
  const rounds = width / 3;
  if (!Number.isInteger(rounds) || ![3,5,6,7].includes(word)) throw Error("domain");
  const whites = word === 7 ? 0 : rounds;
  const variableBits = Math.min(lowBits, whites);
  const size = 2 ** variableBits;
  const L = BigInt(size);
  const all = (1n << L) - 1n;
  const groups = 2 ** (whites - variableBits);
  const variable = [];
  for (let j = 0; j < variableBits; j++) {
    let x = 0n;
    for (let i = 0; i < size; i++) if (i & 2 ** j) x |= 1n << BigInt(i);
    variable.push(x);
  }
  const isBlack = t => (word >> (t % 3)) & 1;
  let wall = 0n;
  for (let t = width-1; t >= 0; t--) wall = (wall << L) | (isBlack(t) ? all : 0n);
  const nibbleWeights = [0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
  function pop(x) {
    let count = 0;
    for (const digit of x.toString(16)) count += nibbleWeights[parseInt(digit, 16)];
    return count;
  }
  const counts = {};
  let largest = -1;
  let extrema = [];
  let ticks = 0;
  for (let group = 0; group < groups; group++) {
    let c = 0n;
    for (let t = width-1; t >= 0; t--) {
      const j = Math.floor(t / 3);
      const free = j < variableBits ? variable[j] : ((group >> (j-variableBits)) & 1) ? all : 0n;
      const digit = isBlack(t) ? (isBlack(t+1) ? 0n : all) : free;
      c = (c << L) | digit;
    }
    let e = wall;
    let seed = 0n;
    for (let j = 0; j < width; j++) {
      seed |= (c & all) << (BigInt(j) * L);
      const left = (c >> L) ^ (c | e);
      e = c;
      c = left;
    }
    let row = seed;
    let live = all;
    for (let t = 0; live; t++) {
      if (t > 300) throw Error("unsettled finite word");
      const on = isBlack(t);
      const next = isBlack(t+1);
      const hit = on ? live & (next ? row : ~row) : 0n;
      if (hit) {
        if (t < width) throw Error("reconstruction mismatch");
        counts[t] = (counts[t] || 0) + pop(hit);
        if (t > largest) {
          largest = t;
          extrema = [];
        }
        if (t === largest) {
          for (let rest = hit; rest; rest &= rest-1n) {
            const lane = (rest & -rest).toString(2).length-1;
            let x = 0n;
            for (let j = 0; j < width; j++) {
              const coordinate = BigInt(j) * L + BigInt(lane);
              x |= ((seed >> coordinate) & 1n) << BigInt(j);
            }
            extrema.push({code:group*size+lane,seed:x.toString()});
          }
        }
      }
      live &= ~hit;
      row = (row>>L) ^ (row | (row<<L) | (on ? all : 0n));
      ticks++;
    }
  }
  if (Object.values(counts).reduce((a,b)=>a+b,0)!==2**whites) throw Error("coverage");
  return {width,word,freeBits:whites,lanes:size,groups,packedTicks:ticks,maximum:largest,extrema,
    lateHistogram:counts};
}

const results = [18,36,60].flatMap(width => [3,5,6,7].map(word =>
  rotated(width, word, 10)));
console.log(JSON.stringify(results, null, 2));
