function densityAudit(maxWidth = 12) {
  const counts = { columns: 0, total: 0, periodNine: 0, periodSixteen: 0, transient: 0 };
  const perWidth = [];
  for (let width = 1; width <= maxWidth; width++) {
    const size = 2 ** width;
    const mask = size - 1;
    const next = new Uint32Array(size);
    const windows = [];
    for (let row = 0; row < size; row++) {
      const left = ((row << 1) & mask) | (row >> (width - 1));
      const right = (row >> 1) | ((row & 1) << (width - 1));
      next[row] = (left ^ (row | right)) & mask;
      windows[row] = [];
      for (let column = 0; column < width; column++) {
        let population = 0;
        let first = Infinity;
        let firstBeyondThree = Infinity;
        for (let j = 0; j < 188; j++) {
          const source = ((column - 1 - j) % width + width) % width;
          if (!((row >> source) & 1)) continue;
          population++;
          first = Math.min(first, j);
          if (j >= 3) firstBeyondThree = Math.min(firstBeyondThree, j);
        }
        windows[row][column] = { population, first, firstBeyondThree };
      }
    }
    const before = counts.total;
    for (let seed = 0; seed < size; seed++) {
      const seen = new Map();
      const history = [];
      let row = seed;
      while (!seen.has(row)) {
        seen.set(row, history.length);
        history.push(row);
        row = next[row];
      }
      const onset = seen.get(row);
      const length = history.length - onset;
      for (let c = 0; c < width; c++) {
        const bit = t => {
          const index = t < history.length ? t : onset + (t - onset) % length;
          return (history[index] >> c) & 1;
        };
        const word = Array.from({length}, (_, i) => bit(onset + i));
        if (!word.some(Boolean)) continue;
        let period = 0;
        for (let p = 1; p <= Math.min(length, 25); p++) {
          if (length % p === 0 && word.every((b, i) => b === word[(i + p) % length])) {
            period = p;
            break;
          }
        }
        if (!period) continue;
        let start = onset;
        while (start > 0 && bit(start - 1) === bit(start - 1 + period)) start--;
        counts.columns++;
        for (let t = start; t < history.length; t++) {
          const window = windows[history[t]][c];
          counts.total++;
          if (t < onset) counts.transient++;
          if (window.first > 65) throw Error("No western black site through index 65");
          if (period <= 9) {
            counts.periodNine++;
            if (window.population < 4) throw Error("Fewer than four western black sites");
          }
          if (period <= 16) {
            counts.periodSixteen++;
            if (window.firstBeyondThree > 116) throw Error("Western prefix matches a small seed");
          }
        }
      }
    }
    perWidth.push({width, initial_rows: size, late_phase_tests: counts.total - before});
  }
  const seed = [2, 67, 128].reduce((v, j) => v | (1n << BigInt(j)), 0n);
  for (let sample = 0; sample < 128; sample++) {
    let x = seed;
    for (let i = 0; i < 180; i++) {
      const value = ((i + 13) * (sample + 1) * 2654435761) >>> ((i + sample) % 24);
      if (value & 1) x |= 1n << BigInt(i + 188);
    }
    for (let t = 0; t <= 187; t++) {
      const black = t % 9 === 7;
      const nextBlack = (t + 1) % 9 === 7;
      const hit = black && Boolean(x & 1n) === nextBlack;
      if (hit !== (t === 187)) throw Error("Wrong first law-breaking age");
      x = (x >> 1n) ^ (x | ((x << 1n) | BigInt(black)));
    }
  }
  return {
    ring_widths: [1, maxWidth],
    complete_initial_rows: 2 ** (maxWidth + 1) - 2,
    nonwhite_periodic_columns_tested: counts.columns,
    spacetime_tests_p_le_25: counts.total,
    tests_p_le_9: counts.periodNine,
    tests_below_spatially_unrestricted_small_seed_p_le_16: counts.periodSixteen,
    transient_tests_before_global_ring_returns: counts.transient,
    sparse_sharp_age: 187,
    arbitrary_tails_checked_at_and_beyond_site_188: 128,
    per_width: perWidth
  };
}
console.log(JSON.stringify(densityAudit(),null,2));
