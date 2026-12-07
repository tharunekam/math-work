export default () => {
  function optimize(original, cuts, options = {}) {
    const labels = (options.initialLabels || original).slice();
    const count = labels.length;
    const sorted = original.slice().sort((a, b) => a - b);
    if (labels.slice().sort((a, b) => a - b).join(",") !== sorted.join(",")) {
      throw new Error("initial labels are not a permutation");
    }
    const incidents = Array.from({ length: count }, () => []);
    const denominators = [];
    const values = [];
    const penalties = [];
    const weights = cuts.map(() => 1);
    const marks = cuts.map(() => 0);
    const changes = cuts.map(() => 0);
    const labelIndex = new Map(sorted.map((label, index) => [label, index]));
    const tabu = new Int32Array(count * count).fill(-1);
    let version = 0;
    let randomState = (options.seed || 1) >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    for (let index = 0; index < cuts.length; index++) {
      let denominator = 0;
      for (let slot = 0; slot < count; slot++) {
        const coefficient = cuts[index].coefficients[slot];
        if (coefficient) incidents[slot].push(index);
        denominator += coefficient * coefficient;
      }
      denominators.push(Math.max(1, denominator));
    }
    const directed = new Map();
    for (const cut of cuts) {
      const terms = cut.coefficients.map((coefficient, slot) => [slot, coefficient])
        .filter(([, coefficient]) => coefficient);
      if (terms.length !== 2 || terms[0][1] + terms[1][1] !== 0 ||
          Math.abs(terms[0][1]) !== 1) continue;
      const positive = terms.find(([, coefficient]) => coefficient === 1)[0];
      const negative = terms.find(([, coefficient]) => coefficient === -1)[0];
      const key = positive + "," + negative;
      directed.set(key, Math.min(directed.get(key) ?? Infinity, -cut.constant));
    }
    const consecutive = [];
    for (const [key, upper] of directed) {
      const [first, second] = key.split(",").map(Number);
      if (first < second && upper <= 1 &&
          (directed.get(second + "," + first) ?? Infinity) <= 1) {
        consecutive.push([first, second]);
      }
    }

    const cost = (index, value) => Math.max(0, value) ** 2 / denominators[index];
    let energy = 0;
    function recompute() {
      energy = 0;
      for (let index = 0; index < cuts.length; index++) {
        let value = cuts[index].constant;
        for (let slot = 0; slot < count; slot++) value += cuts[index].coefficients[slot] * labels[slot];
        values[index] = value;
        penalties[index] = cost(index, value);
        energy += penalties[index];
      }
    }
    recompute();
    let best = { energy, labels: labels.slice(), move: 0 };
    let moves = 0;
    let evaluations = 0;
    let blockMoves = 0;
    let breakoutUpdates = 0;
    const started = Date.now();
    const history = [{ move: 0, energy }];
    while (moves < (options.moves ?? 10000) &&
        Date.now() - started < (options.milliseconds ?? 20000) && energy > 1e-12) {
      let worst = 0;
      for (let index = 1; index < cuts.length; index++) {
        if (penalties[index] * weights[index] > penalties[worst] * weights[worst]) worst = index;
      }
      const support = cuts[worst].coefficients.map((coefficient, slot) => [slot, coefficient])
        .filter(([, coefficient]) => coefficient)
        .sort((a, b) => Math.abs(b[1]) - Math.abs(a[1]))
        .slice(0, options.supportLimit ?? 16).map(([slot]) => slot);
      if (!support.length) return { status: "constant_contradiction", best, moves, history };
      let chosen = null;
      let bestDelta = Infinity;
      const touched = [];
      function consider(positions, replacement) {
        version++;
        touched.length = 0;
        let forbidden = false;
        for (let entry = 0; entry < positions.length; entry++) {
          const slot = positions[entry];
          if (tabu[slot * count + labelIndex.get(replacement[entry])] > moves) forbidden = true;
          const change = replacement[entry] - labels[slot];
          for (const index of incidents[slot]) {
            if (marks[index] !== version) {
              marks[index] = version;
              changes[index] = 0;
              touched.push(index);
            }
            changes[index] += change * cuts[index].coefficients[slot];
          }
        }
        let delta = 0;
        let rawDelta = 0;
        for (const index of touched) {
          const difference = cost(index, values[index] + changes[index]) - penalties[index];
          rawDelta += difference;
          delta += weights[index] * difference;
        }
        evaluations++;
        if (forbidden && energy + rawDelta >= best.energy - 1e-10) return;
        if (delta < bestDelta - 1e-10 ||
            (Math.abs(delta - bestDelta) <= 1e-10 && random() < 0.5)) {
          bestDelta = delta;
          chosen = { positions: positions.slice(), replacement: replacement.slice(), rawDelta };
        }
      }

      const considered = new Set();
      for (const first of support) {
        for (let second = 0; second < count; second++) {
          if (first === second) continue;
          const key = Math.min(first, second) * count + Math.max(first, second);
          if (considered.has(key)) continue;
          considered.add(key);
          consider([first, second], [labels[second], labels[first]]);
        }
      }
      if (options.blockMoves !== false) {
        const positions = new Map(labels.map((label, slot) => [label, slot]));
        for (const [first, second] of consecutive) {
          if (Math.abs(labels[first] - labels[second]) !== 1) continue;
          for (const lower of sorted) {
            const left = positions.get(lower);
            const right = positions.get(lower + 1);
            if (right === undefined || left === first || left === second ||
                right === first || right === second) continue;
            consider([first, second, left, right],
              [labels[left], labels[right], labels[first], labels[second]]);
            consider([first, second, left, right],
              [labels[right], labels[left], labels[second], labels[first]]);
          }
        }
      }
      if (!chosen) return { status: "tabu_limit", best, moves, history };
      if (bestDelta >= -1e-10 && options.breakout !== false) {
        for (let index = 0; index < cuts.length; index++) {
          if (values[index] > 0) weights[index]++;
        }
        breakoutUpdates++;
      }
      const tenure = options.tenure ?? 7;
      for (let entry = 0; entry < chosen.positions.length; entry++) {
        const slot = chosen.positions[entry];
        tabu[slot * count + labelIndex.get(labels[slot])] = moves + tenure;
        labels[slot] = chosen.replacement[entry];
      }
      if (chosen.positions.length > 2) blockMoves++;
      moves++;
      recompute();
      if (energy < best.energy - 1e-10) {
        best = { energy, labels: labels.slice(), move: moves };
        history.push({ move: moves, energy });
      }
      if (moves % (options.restartEvery ?? 3000) === 0 && energy > 0) {
        for (let slot = 0; slot < count; slot++) labels[slot] = best.labels[slot];
        for (let step = 0; step < 3; step++) {
          const first = Math.floor(random() * count);
          const second = Math.floor(random() * count);
          [labels[first], labels[second]] = [labels[second], labels[first]];
        }
        recompute();
      }
    }
    const answer = energy <= 1e-12 ? labels.slice() : best.labels.slice();
    const direct = cuts.map(cut => cut.constant + cut.coefficients.reduce(
      (sum, coefficient, slot) => sum + coefficient * answer[slot], 0));
    const status = direct.every(value => value <= 0) ? "satisfies_cuts" : "search_limit";
    return {
      status, labels: answer, best, moves, evaluations, blockMoves, breakoutUpdates,
      maximum: Math.max(...direct), violations: direct.filter(value => value > 0).length,
      elapsedMs: Date.now() - started, consecutive, history
    };
  }
  return { optimize };
};
