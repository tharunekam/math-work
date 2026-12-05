// Reproduce with Node 22 or newer.
async function alternatingWesternCensus() {
  const spread = Array.from({length:256}, (_, value) => {
    let output = 0n;
    for (let bit = 0; bit < 8; bit++) {
      if (value & (1 << bit)) output |= 1n << BigInt(2 * bit);
    }
    return output;
  });
  const records = [];
  let compact16;
  for (const width of [16, 24, 32, 40]) {
    const free = width / 2;
    const count = 2 ** free;
    const mask = (1n << BigInt(width)) - 1n;
    const boundary = mask / 3n;
    const histogram = {};
    let maximum = -1;
    let witness = 0n;
    const smallSet = new Set();
    for (let choice = 0; choice < count; choice++) {
      const odd = spread[choice & 255]
        | (spread[(choice >>> 8) & 255] << 16n)
        | (spread[(choice >>> 16) & 255] << 32n);
      const observations = boundary | (odd << 1n);
      let previous = boundary;
      let current = observations;
      let remaining = mask;
      let seed = 0n;
      for (let j = 0; j < width; j++) {
        seed |= (current & 1n) << BigInt(j);
        const next = (current >> 1n) ^ (current | previous);
        remaining >>= 1n;
        previous = current & remaining;
        current = next & remaining;
      }
      if (width === 16) smallSet.add(Number(seed));
      let row = seed;
      let violation = -1;
      for (let t = 0; t <= 512; t++) {
        if (t < width && (row & 1n) !== ((observations >> BigInt(t)) & 1n)) {
          throw Error("Inverse reconstruction did not reproduce its complete observation word");
        }
        if (t % 2 === 0 && !(row & 1n)) {
          violation = t;
          break;
        }
        const right = t % 2 === 0 ? 1n : 0n;
        row = (row >> 1n) ^ (row | (row << 1n) | right);
      }
      if (violation < width) throw Error("A candidate failed before its certified prefix or survived the bound");
      histogram[violation] = (histogram[violation] ?? 0) + 1;
      if (violation > maximum) {
        maximum = violation;
        witness = seed;
      }
      if (choice % 65536 === 65535) await new Promise(resolve => setTimeout(resolve, 0));
    }
    if (width === 16) compact16 = smallSet;
    records.push({width, free_observations:free, feasible_initial_words:count,
      maximum_first_violation:maximum, witness:"0x"+witness.toString(16), histogram,
      complete_observation_words_reproduced:count});
  }
  const exhaustive16 = new Set();
  for (let seed = 0; seed < 65536; seed++) {
    let row = BigInt(seed);
    let survives = true;
    for (let t = 0; t < 16; t++) {
      if (t % 2 === 0 && !(row & 1n)) {
        survives = false;
        break;
      }
      row = (row >> 1n) ^ (row | (row << 1n) | (t % 2 === 0 ? 1n : 0n));
    }
    if (survives) exhaustive16.add(seed);
  }
  if (compact16.size !== 256 || exhaustive16.size !== 256
      || [...compact16].some(seed => !exhaustive16.has(seed))) {
    throw Error("Compressed and full initial-state enumerations disagree");
  }
  return {driver:"10", black_time_law:"X(t,0)=true at every even t",
    initial_support:"X(0,j)=false for j at least width",
    method:"Reconstruct the initial western prefix from the first width near-wall observations. Even readings are fixed by the black-time law and all odd readings are enumerated. Replay every full observation word under the forward half-line recurrence before checking its first violation.",
    direct_enumeration_crosscheck:{width:16,initial_words:65536,exact_feasible_set_size:256},
    records, kernel_verified:false, universal_H2_proved:false, root_proved:false};
}
console.log(JSON.stringify(await alternatingWesternCensus(), null, 2));
