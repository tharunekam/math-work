
// Share the mode/prefix equations between targets. Each target still visits
// modes, first-class sizes, and missing totals in the original helper's order.
export function homogeneousMarkersMany(jobs, markerSize, bound = 256) {
  const states = jobs.map(job => ({
    target: job.target,
    open: new Set(job.totals),
    rows: [],
    checked: 0,
    largestB: bound,
  }));
  const role = (mode, count) =>
    mode === 2 ? count : mode === 1 && count > 0 ? 1 : 0;
  const tri = n => n * (n - 1) / 2;
  const positions = markerSize === 1 ?
    [0, 1, 2, 3, 5, 6, 7, 8] : [0, 1, 2, 3, 4, 5, 6, 7, 8];

  function firstB(equation, total, quadratic) {
    const {base, one, constant, linear} = equation;
    if (base === total) return 0;
    if (one === total) return 1;
    if (!quadratic) {
      if (!linear) return constant === total ? 2 : Infinity;
      const b = (total - constant) / linear;
      return Number.isInteger(b) && b >= 2 ? b : Infinity;
    }
    const discriminant = (2 * linear - 1) ** 2 + 8 * (total - constant);
    if (discriminant < 0) return Infinity;
    const root = Math.sqrt(discriminant);
    if (!Number.isInteger(root)) return Infinity;
    const b = (root - (2 * linear - 1)) / 2;
    return Number.isInteger(b) && b >= 2 ? b : Infinity;
  }

  for (let modeCode = 0; modeCode < 3 ** positions.length; modeCode++) {
    if (states.every(state => state.open.size === 0)) break;
    const modes = Array(9).fill(0);
    let remainingCode = modeCode;
    for (const position of positions) {
      modes[position] = remainingCode % 3;
      remainingCode = Math.floor(remainingCode / 3);
    }
    const fullCode = modes.reduce((sum, mode, i) => sum + mode * 3 ** i, 0);
    const quadratic = modes[2] === 2;
    for (const state of states) state.largestB = bound;

    for (let a = 0; a <= bound; a++) {
      if (states.every(state => state.open.size === 0 || state.largestB < 0)) break;
      const equations = [];
      for (let z = 0; z <= markerSize; z++) {
        const base = 1
          + role(modes[0], tri(a))
          + role(modes[1], a)
          + role(modes[4], tri(z))
          + role(modes[5], z)
          + role(modes[7], a * z);
        const one = base
          + role(modes[3], 1)
          + role(modes[6], a)
          + role(modes[8], z);
        const constant = base
          + (modes[2] === 1 ? 1 : 0)
          + (modes[3] === 1 ? 1 : 0)
          + (modes[6] === 1 && a > 0 ? 1 : 0)
          + (modes[8] === 1 && z > 0 ? 1 : 0);
        const linear = (modes[3] === 2 ? 1 : 0)
          + (modes[6] === 2 ? a : 0)
          + (modes[8] === 2 ? z : 0);
        equations.push({base, one, constant, linear});
      }

      for (const state of states) {
        if (state.open.size === 0 || state.largestB < 0) continue;
        for (const equation of equations) {
          state.largestB = Math.min(
            state.largestB, firstB(equation, state.target, quadratic) - 1
          );
        }
        if (state.largestB < 0) continue;
        for (const total of state.open) {
          const b = firstB(equations[markerSize], total, quadratic);
          state.checked++;
          if (b <= state.largestB) {
            state.rows.push([state.target, total, a, b, markerSize, fullCode]);
            state.open.delete(total);
          }
        }
      }
    }
  }

  return states.map(state => ({
    target: state.target,
    rows: state.rows,
    remaining: [...state.open].sort((a, b) => a - b),
    checked: state.checked,
  }));
}
