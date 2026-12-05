// Reproduce every fixed-strip graph for widths four through twenty-two.
// Run with Node 22 or newer using "node fixed-strip-census.mjs".
function fixedStripCensus() {
  const records = [];
  for (let width = 4; width <= 22; width++) {
    const size = 2 ** width;
    const mask = size - 1;
    let states = Array.from({length: size}, (_, word) => word);
    const present = new Uint8Array(size);
    const changes = [];
    let lastPrefix = -1;
    let stationaryAt = null;
    for (let tick = 0; tick <= 200; tick++) {
      let commonOnes = mask;
      let commonZeros = mask;
      for (const word of states) {
        commonOnes &= word;
        commonZeros &= mask ^ word;
      }
      const fixed = commonOnes | commonZeros;
      let prefix = 0;
      while (prefix < width && ((fixed >>> prefix) & 1)) prefix++;
      if (prefix !== lastPrefix) {
        changes.push({tick, controlled_prefix: prefix, words: states.length,
          value: commonOnes & ((1 << prefix) - 1)});
        lastPrefix = prefix;
      }
      present.fill(0);
      const next = [];
      for (const word of states) {
        for (let boundary = 0; boundary < 2; boundary++) {
          const image = (((word << 1) | 1)
            ^ (word | (word >>> 1) | (boundary << (width - 1)))) & mask;
          if (!present[image]) {
            present[image] = 1;
            next.push(image);
          }
        }
      }
      if (next.length === states.length && states.every(word => present[word])) {
        stationaryAt = tick;
        break;
      }
      states = next;
    }
    if (stationaryAt === null) throw Error("The image sequence did not stabilize");
    records.push({width, changes, stationaryAt, last_count: states.length});
  }
  return records;
}
console.log(JSON.stringify(fixedStripCensus(), null, 2));
