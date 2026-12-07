/** Compute the largest four-term-progression-free submask of every available mask. */
export function maskCapacities(width) {
  if (!Number.isInteger(width) || width < 1 || width > 21) {
    throw Error("mask capacity width must be between 1 and 21");
  }
  const size = 2 ** width;
  const capacities = new Uint8Array(size);
  const populations = new Uint8Array(size);
  const progressions = [];
  for (let step = 1; 3 * step < width; step++) {
    for (let start = 0; start + 3 * step < width; start++) {
      let row = 0;
      for (let index = 0; index < 4; index++) row |= 1 << (start + index * step);
      progressions.push(row);
    }
  }
  for (let mask = 1; mask < size; mask++) {
    populations[mask] = 1 + populations[mask & (mask - 1)];
    const forbidden = progressions.find(row => (mask & row) === row);
    if (forbidden === undefined) {
      capacities[mask] = populations[mask];
      continue;
    }
    // Every free submask omits at least one point from this four-term progression.
    for (let points = forbidden; points !== 0; points &= points - 1) {
      const omitted = points & -points;
      capacities[mask] = Math.max(capacities[mask], capacities[mask ^ omitted]);
    }
  }
  return capacities;
}

/** Independent subset maximum, using a bitwise progression test and the subset lattice. */
export function checkMaskCapacities(width, capacities) {
  if (capacities.length !== 2 ** width) throw Error("wrong capacity table length");
  const maximum = new Uint8Array(capacities.length);
  for (let mask = 0; mask < maximum.length; mask++) {
    let free = true;
    for (let step = 1; 3 * step < width; step++) {
      if (mask & (mask >>> step) & (mask >>> (2 * step)) & (mask >>> (3 * step))) {
        free = false;
        break;
      }
    }
    if (free) maximum[mask] = popcount(mask);
  }
  for (let bit = 1; bit < maximum.length; bit *= 2) {
    for (let mask = bit; mask < maximum.length; mask++) {
      if (mask & bit) maximum[mask] = Math.max(maximum[mask], maximum[mask ^ bit]);
    }
  }
  for (let mask = 0; mask < maximum.length; mask++) {
    if (maximum[mask] !== capacities[mask]) throw Error("incorrect capacity at mask " + mask);
  }
}

function popcount(word) {
  word -= (word >>> 1) & 0x55555555;
  word = (word & 0x33333333) + ((word >>> 2) & 0x33333333);
  word = (word + (word >>> 4)) & 0x0f0f0f0f;
  return (word * 0x01010101) >>> 24;
}

function groupLayouts(width, groupWidth, offsets) {
  const full = (1 << groupWidth) - 1;
  return offsets.map(offset => {
    if (!Number.isInteger(offset) || offset < 0 || offset >= groupWidth) {
      throw Error("offset outside capacity block");
    }
    const blocks = [];
    if (offset > 0) blocks.push([1, (1 << offset) - 1]);
    for (let start = offset; start < width; start += groupWidth) {
      blocks.push([2 ** start, full]);
    }
    return blocks;
  });
}

function groupBound(possible, blocks, table) {
  let upper = 0;
  for (const [divisor, mask] of blocks) {
    upper += table[Math.floor(possible / divisor) & mask];
  }
  return upper;
}

/** Enumerate in increasing printed-mask order. Point zero is printed as the highest bit. */
export function boundedCensus(width, wanted, caps, mode, output, groups = null) {
  if (!Number.isInteger(width) || width < 1 || width > 45 || caps.length < width ||
      !Number.isInteger(wanted) || wanted < 0 || wanted > width + 1 ||
      ![0, 1, 2, 3, 4].includes(mode)) {
    throw Error("invalid finite census");
  }
  if (mode >= 3 && (!groups || groups.table.length !== 2 ** groups.width)) {
    throw Error("missing exact mask capacities");
  }
  const layouts = mode >= 3 ? groupLayouts(width, groups.width, groups.offsets) : [];
  const powers = Array.from({length: width}, (_, i) => 2 ** i);
  const lowBit = powers.map((_, i) => i < 32 ? 1 << i : 0);
  const highBit = powers.map((_, i) => i < 32 ? 0 : 1 << (i - 32));
  const allLow = width < 32 ? (1 << width) - 1 : 0xffffffff;
  const allHigh = (1 << Math.max(0, width - 32)) - 1;
  const futureLow = Array.from({length: width + 1}, (_, i) =>
    i < 32 ? allLow & (0xffffffff << i) : 0);
  const futureHigh = Array.from({length: width + 1}, (_, i) =>
    i <= 32 ? allHigh : allHigh & (0xffffffff << (i - 32)));
  const rules = powers.map((_, point) => {
    const rows = [];
    for (let step = 1; 2 * step <= point && point + step < width; step++) {
      const first = point - 2 * step, second = point - step, last = point + step;
      rows.push([lowBit[first] | lowBit[second], highBit[first] | highBit[second],
        lowBit[last], highBit[last]]);
    }
    return rows;
  });
  const result = {n: width, want: wanted, mode, nodes: 0, solutions: 0,
    capacityPrunes: 0, availabilityPrunes: 0, spanPrunes: 0};
  if (mode >= 3) result.groupPrunes = 0;

  function visit(point, needed, pastLow, pastHigh, bannedLow, bannedHigh, mask) {
    result.nodes++;
    if (needed === 0) {
      result.solutions++;
      if (output) output(mask);
      return;
    }
    if (point === width || (point > 0 && caps[width - point] < needed)) {
      result.capacityPrunes++;
      return;
    }
    const openLow = futureLow[point] & ~bannedLow;
    const openHigh = futureHigh[point] & ~bannedHigh;
    if (mode >= 1 && popcount(openLow) + popcount(openHigh) < needed) {
      result.availabilityPrunes++;
      return;
    }
    if (mode >= 2) {
      const first = openLow ? 31 - Math.clz32(openLow & -openLow) :
        63 - Math.clz32(openHigh & -openHigh);
      const last = openHigh ? 63 - Math.clz32(openHigh) : 31 - Math.clz32(openLow);
      const span = last - first + 1;
      if (span < width && caps[span] < needed) {
        result.spanPrunes++;
        return;
      }
      point = first;
    }
    if (mode >= 3) {
      const future = (openLow >>> 0) + 2 ** 32 * (openHigh >>> 0);
      const possible = ((openLow | pastLow) >>> 0) + 2 ** 32 * ((openHigh | pastHigh) >>> 0);
      for (const blocks of layouts) {
        if (groupBound(future, blocks, groups.table) < needed ||
            (mode >= 4 && groupBound(possible, blocks, groups.table) < wanted)) {
          result.groupPrunes++;
          return;
        }
      }
    }
    visit(point + 1, needed, pastLow, pastHigh, bannedLow, bannedHigh, mask);
    if ((bannedLow & lowBit[point]) || (bannedHigh & highBit[point])) return;
    let nextLow = bannedLow, nextHigh = bannedHigh;
    for (const [left, right, absentLow, absentHigh] of rules[point]) {
      if ((pastLow & left) === left && (pastHigh & right) === right) {
        nextLow |= absentLow;
        nextHigh |= absentHigh;
      }
    }
    visit(point + 1, needed - 1, pastLow | lowBit[point], pastHigh | highBit[point],
      nextLow, nextHigh, mask + powers[width - 1 - point]);
  }
  visit(0, wanted, 0, 0, 0, 0, 0);
  return result;
}
