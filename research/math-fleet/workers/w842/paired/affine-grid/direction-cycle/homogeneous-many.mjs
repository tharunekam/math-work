// Enumerate common palettes once while retaining each target's prefix frontier.
export function homogeneousMany(jobs, markerSize, bound = 256, onProgress = () => {}) {
  if (!Number.isInteger(markerSize) || markerSize < 0 ||
      !Number.isInteger(bound) || bound < 0) {
    throw new Error("Marker size and bound must be nonnegative integers");
  }
  const states = jobs.map(job => ({
    target: job.target,
    open: new Set(job.totals),
    rows: [],
    largestB: bound,
  }));
  if (new Set(states.map(state => state.target)).size !== states.length) {
    throw new Error("Targets must be distinct");
  }
  const maximumTarget = Math.max(0, ...states.map(state => state.target));
  const byTarget = Array(maximumTarget + 1).fill(null);
  const waiting = new Map();
  let outstanding = 0;
  for (const state of states) {
    byTarget[state.target] = state;
    for (const total of state.open) {
      if (!Number.isInteger(total) || total <= state.target) {
        throw new Error("Each required total must be an integer above its target");
      }
      if (!waiting.has(total)) waiting.set(total, new Set());
      waiting.get(total).add(state);
      outstanding++;
    }
  }
  const triangle = n => n * (n - 1) / 2;
  const role = (mode, count) =>
    mode === 2 ? count : mode === 1 && count > 0 ? 1 : 0;
  const positions = markerSize === 0 ? [0, 1, 2, 3, 6] :
    markerSize === 1 ? [0, 1, 2, 3, 5, 6, 7, 8] :
    [0, 1, 2, 3, 4, 5, 6, 7, 8];

  for (let code = 0; code < 3 ** positions.length && outstanding > 0; code++) {
    const modes = Array(9).fill(0);
    let remainingCode = code;
    for (const position of positions) {
      modes[position] = remainingCode % 3;
      remainingCode = Math.floor(remainingCode / 3);
    }
    const fullCode = modes.reduce((sum, mode, i) => sum + mode * 3 ** i, 0);
    const first = Array.from({length: bound + 1}, (_, a) =>
      role(modes[0], triangle(a)) + role(modes[1], a));
    const second = Array.from({length: bound + 1}, (_, b) =>
      role(modes[2], triangle(b)) + role(modes[3], b));
    const third = Array.from({length: markerSize + 1}, (_, z) =>
      role(modes[4], triangle(z)) + role(modes[5], z));
    for (const state of states) {
      state.largestB = state.open.size ? bound : -1;
    }

    for (let a = 0; a <= bound && outstanding > 0; a++) {
      const largestB = Math.max(...states.map(state => state.largestB));
      if (largestB < 0) break;
      const bases = third.map((value, z) =>
        1 + first[a] + value + role(modes[7], a * z));
      for (let b = 0; b <= largestB; b++) {
        const common = second[b] + role(modes[6], a * b);
        let total = 0;
        for (let z = 0; z <= markerSize; z++) {
          total = bases[z] + common + role(modes[8], b * z);
          if (total <= maximumTarget) {
            const forbidden = byTarget[total];
            if (forbidden && b <= forbidden.largestB) {
              forbidden.largestB = b - 1;
            }
          }
        }
        const candidates = waiting.get(total);
        if (!candidates) continue;
        for (const state of candidates) {
          if (b > state.largestB) continue;
          state.rows.push([state.target, total, a, b, markerSize, fullCode]);
          state.open.delete(total);
          candidates.delete(state);
          outstanding--;
          if (state.open.size === 0) state.largestB = -1;
        }
        if (candidates.size === 0) waiting.delete(total);
      }
    }
    if (code % 729 === 728) {
      onProgress({markerSize,completedModes:code + 1,outstanding});
    }
  }

  return states.map(state => ({
    target: state.target,
    rows: state.rows,
    remaining: [...state.open].sort((a, b) => a - b),
  }));
}
