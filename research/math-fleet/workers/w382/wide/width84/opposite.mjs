/** Count completions of a fixed left half using only the 4-term progressions on the physical board. */
export function oppositeCounter() {
  const blockSize = 21;
  const base = 2 ** blockSize;
  const full = base - 1;

  // capacity[m] is the largest 4-AP-free submask of m on 21 consecutive positions.
  const capacity = new Uint8Array(base);
  for (let mask = 1; mask < base; mask++) {
    let free = true;
    for (let step = 1; 3 * step < blockSize; step++) {
      if (mask & mask >>> step & mask >>> (2 * step) & mask >>> (3 * step)) {
        free = false;
        break;
      }
    }
    if (free) {
      for (let bits = mask; bits; bits &= bits - 1) capacity[mask]++;
    }
  }
  for (let bit = 1; bit < base; bit *= 2) {
    for (let offset = 0; offset < base; offset += 2 * bit) {
      for (let mask = offset + bit; mask < offset + 2 * bit; mask++) {
        capacity[mask] = Math.max(capacity[mask], capacity[mask-bit]);
      }
    }
  }

  const singletons = [];
  const triggered = Array.from({length: 42}, () => []);
  for (let step = 1; 3 * step < 84; step++) {
    for (let start = 0; start + 3 * step < 84; start++) {
      const positions = [start, start + step, start + 2 * step, start + 3 * step];
      const right = positions.filter(j => j >= 42).map(j => j - 42);
      if (!right.length) continue;
      const leftMask = [0, 0];
      for (const j of positions) {
        if (j < 42) leftMask[Math.floor(j/blockSize)] |= 1 << (j % blockSize);
      }
      const earlier = [0, 0];
      for (const j of right.slice(0, -2)) earlier[Math.floor(j/blockSize)] |= 1 << (j % blockSize);
      const last = right.at(-1);
      const forbidden = [0, 0];
      forbidden[Math.floor(last/blockSize)] = 1 << (last % blockSize);
      if (right.length === 1) singletons.push([...leftMask, ...forbidden]);
      else triggered[right.at(-2)].push([...leftMask, ...earlier, ...forbidden]);
    }
  }

  return function count(left, demand, onAnswer = null) {
    const leftLo = left % base;
    const leftHi = Math.floor(left / base);
    let nodes = 0;
    let answers = 0;
    let blockedLo = 0;
    let blockedHi = 0;
    for (const [lo, hi, omitLo, omitHi] of singletons) {
      if ((lo & leftLo) === lo && (hi & leftHi) === hi) {
        blockedLo |= omitLo;
        blockedHi |= omitHi;
      }
    }
    const allowedLo = full ^ blockedLo;
    const allowedHi = full ^ blockedHi;
    if (capacity[allowedLo] + capacity[allowedHi] < demand) return {nodes, answers};

    const rules = triggered.map(rows => rows.filter(([lo, hi]) =>
      (lo & leftLo) === lo && (hi & leftHi) === hi));
    function visit(chosenLo, chosenHi, openLo, openHi, sizeLo, sizeHi) {
      nodes++;
      if (sizeLo + sizeHi === demand) {
        answers++;
        if (onAnswer) onAnswer(chosenLo + base * chosenHi);
        return;
      }
      const roomLo = Math.min(capacity[openLo], capacity[chosenLo | openLo] - sizeLo);
      const roomHi = Math.min(capacity[openHi], capacity[chosenHi | openHi] - sizeHi);
      if (sizeLo + sizeHi + roomLo + roomHi < demand) return;
      const lo = openLo & -openLo;
      const hi = lo ? 0 : openHi & -openHi;
      const pivot = 31 - Math.clz32(lo || hi) + (lo ? 0 : blockSize);
      const restLo = openLo ^ lo;
      const restHi = openHi ^ hi;
      let nextLo = restLo;
      let nextHi = restHi;
      for (const [, , a, b, omitLo, omitHi] of rules[pivot]) {
        if ((a & chosenLo) === a && (b & chosenHi) === b) {
          nextLo &= ~omitLo;
          nextHi &= ~omitHi;
        }
      }
      visit(chosenLo | lo, chosenHi | hi, nextLo, nextHi, sizeLo + Number(!!lo), sizeHi + Number(!!hi));
      visit(chosenLo, chosenHi, restLo, restHi, sizeLo, sizeHi);
    }
    visit(0, 0, allowedLo, allowedHi, 0, 0);
    return {nodes, answers};
  };
}
