// Run with node pointwise-minimum.js. No packages are required.
function census(width) {
  const size = 2 ** width;
  const mask = size - 1;
  const seen = new Uint8Array(Math.ceil(size / 8));
  const periods = {};
  let visited = 0;
  let longest = 0;
  let witness = 0;
  for (let start = 0; start < size; start++) {
    if (seen[start >>> 3] & (1 << (start & 7))) continue;
    let x = start;
    let len = 0;
    do {
      const byte = x >>> 3, bit = 1 << (x & 7);
      if (seen[byte] & bit) throw Error('Nonpermutation intersection');
      seen[byte] |= bit;
      visited++;
      len++;
      x = (x ^ (((x << 1) | 1) | ((x << 2) | 2))) & mask;
    } while (x !== start);
    if (len & (len - 1)) throw Error('Nondyadic cycle');
    periods[len] = (periods[len] || 0) + 1;
    if (len > longest) { longest = len; witness = start; }
  }
  if (visited !== size) throw Error('Incomplete traversal');
  return {width, states: size, periods, longest, witness};
}

function liftCensus(lastWidth) {
  let orbits = [[1,1]];
  const levels = [{width:0,states:1,periods:{1:1},longest:1,witness:0}];
  for (let j = 1; j <= lastWidth; j++) {
    const top = 2 ** j;
    const mask = 2 * top - 1;
    const next = [];
    const periods = {};
    let longest = 0, witness = 0, states = 0;
    for (const [start, p] of orbits) {
      let word = start;
      for (let tick = 0; tick < p; tick++) {
        word = ((word ^ ((word << 1) | (word << 2))) & mask) >>> 0;
      }
      if (word !== start && word !== start + top) throw Error('Lower orbit failed to return');
      const doubled = word === start + top;
      const period = doubled ? 2 * p : p;
      next.push([start, period]);
      if (!doubled) next.push([start + top, period]);
      periods[period] = (periods[period] || 0) + (doubled ? 1 : 2);
      states += 2 * p;
      if (period > longest) { longest = period; witness = (start - 1) / 2; }
    }
    if (states !== top) throw Error('Incomplete orbit lifts');
    levels.push({width:j, states, periods, longest, witness});
    orbits = next;
  }
  return levels;
}

function verifyHighLevels() {
  const j = 26, size = 2 ** j, mask = size - 1;
  const seen = new Uint8Array(size >>> 3);
  const high = [];
  for (let start = 0; start < size; start++) {
    if (seen[start >>> 3] & (1 << (start & 7))) continue;
    let x = start, period = 0;
    do {
      const b = x >>> 3, bit = 1 << (x & 7);
      if (seen[b] & bit) throw Error('Cycle collision at width 26');
      seen[b] |= bit;
      x = (x ^ (((x << 1) | 1) | ((x << 2) | 2))) & mask;
      period++;
    } while (x !== start);
    if (period > 16384) throw Error('Unexpected width-26 period');
    if (period === 16384) high.push(start);
  }
  function after(x, width, count) {
    const mask = 2 ** width - 1;
    for (let i = 0; i < count; i++)
      x = (x ^ (((x << 1) | 1) | ((x << 2) | 2))) & mask;
    return x;
  }
  // A lift doubles a cycle or preserves its length. A maximal cycle upstairs
  // has to project to one of the maximal cycles listed one level below.
  const high27 = high.filter(x => after(x,27,16384) !== x);
  if (high.length !== 302 || high27.length !== 66) throw Error('Bad maximal orbit counts');
  if (high27.some(x => after(x,28,32768) !== x)) throw Error('Unexpected width-28 doubling');
  if (after(99,29,32768) === 99 || after(99,29,65536) !== 99)
    throw Error('Bad length-65536 witness');
  return {maximal26:high.length, doubled27:high27.length, doubled28:0, witness29:99};
}

const direct = Array.from({length:27}, (_,j)=>census(j));
const lifted = liftCensus(29);
for (let j=0;j<direct.length;j++) {
  if (JSON.stringify(direct[j].periods)!==JSON.stringify(lifted[j].periods))
    throw Error('Unequal cycle census at width '+j);
}
console.log(JSON.stringify({
  minimum:lifted.filter((row,j)=>j>0 && row.longest>lifted[j-1].longest).map(row=>row.width),
  high:verifyHighLevels(), direct, lifted
},null,2));
