export const createGapLabelPermutationSearch = (difference, linear) => {
  function normalize(constant, coefficients, extra) {
    function gcd(a, b) {
      a = Math.abs(a);
      b = Math.abs(b);
      while (b) { const next = a % b; a = b; b = next; }
      return a;
    }
    let divisor = Math.abs(constant);
    for (const coefficient of coefficients) divisor = gcd(divisor, coefficient);
    if (!divisor) throw new Error("zero learned inequality");
    return { ...extra, constant: constant / divisor,
      coefficients: coefficients.map(value => value / divisor) };
  }

  function cycleCut(data, target, certificate) {
    const coefficients = Array(data.tiles.length + 1).fill(0);
    let constant = certificate.excess;
    for (const edge of certificate.cycle) {
      const reason = edge.reason;
      if (reason.kind !== "tile_lower" && reason.kind !== "tile_upper") continue;
      const slot = reason.index < data.tiles.length ? reason.index :
        reason.index === data.tiles.length + target ? data.tiles.length : -1;
      if (slot < 0) throw new Error("cycle uses an unassigned panel");
      const coefficient = reason.kind === "tile_lower" ? 1 : -1;
      coefficients[slot] += coefficient;
      constant -= coefficient * reason.label;
    }
    return normalize(constant, coefficients, { kind: "difference_cycle", certificate });
  }

  function value(cut, labels) {
    return cut.constant + cut.coefficients.reduce((sum, coefficient, index) =>
      sum + coefficient * labels[index], 0);
  }

  function search(data, missing, target, options = {}) {
    const original = [...data.tiles.map(tile => tile[0]), missing];
    let labels = options.initialLabels?.slice() ?? original.slice();
    if (labels.slice().sort((a, b) => a - b).join(",") !==
        original.slice().sort((a, b) => a - b).join(",")) throw new Error("invalid initial permutation");
    const count = labels.length;
    let randomState = (options.seed ?? 1) >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    const cuts = [];
    const scales = [];
    const keys = new Set();
    const tabu = new Int32Array(count * count).fill(-100);
    const history = [];
    let values = [];
    let energy = 0;
    let best = null;
    let gateCalls = 0;
    let lpCalls = 0;
    let moves = 0;
    let result = null;
    let status = "move_limit";
    const guidanceWeight = options.guidanceWeight ?? 0.00001;

    function cost(index, entry) {
      const positive = Math.max(0, entry / scales[index]);
      return positive * positive;
    }
    function recompute() {
      values = cuts.map(cut => value(cut, labels));
      energy = values.reduce((sum, entry, index) => sum + cost(index, entry), 0);
    }
    function addCut(cut) {
      if (!cut || !Number.isSafeInteger(cut.constant) ||
          cut.coefficients.some(coefficient => !Number.isSafeInteger(coefficient)) ||
          cut.coefficients.length !== count) throw new Error("invalid learned inequality");
      const key = cut.constant + "|" + cut.coefficients.join(",");
      if (keys.has(key)) throw new Error("repeated violated cut");
      if (value(cut, labels) <= 0) throw new Error("cut does not reject its source assignment");
      keys.add(key);
      cuts.push(cut);
      scales.push(Math.max(1, Math.sqrt(cut.coefficients.reduce((sum, coefficient) =>
        sum + coefficient * coefficient, 0))));
      recompute();
      best = { energy, labels: labels.slice(), move: moves };
      history.push({ move: moves, cutCount: cuts.length, kind: cut.kind,
        violation: values[values.length - 1], energy });
    }

    while (moves < (options.moves ?? 20000)) {
      if (values.every(entry => entry <= 0)) {
        const candidate = { ...data, tiles: data.tiles.map((tile, index) =>
          [labels[index], ...tile.slice(1)]) };
        const positive = candidate.tiles.map((tile, index) => [index, tile[0]]);
        positive.push([data.tiles.length + target, labels[count - 1]]);
        const exact = difference.solve(candidate, positive);
        gateCalls++;
        if (exact.status === "positive_cycle") {
          addCut(cycleCut(data, target, exact));
        } else {
          if (lpCalls >= (options.lpLimit ?? 200)) { status = "lp_limit"; break; }
          const checked = linear.solve(candidate, labels[count - 1], target);
          lpCalls++;
          if (checked.status === "packing") { result = checked; status = "packing"; break; }
          if (checked.certificate) {
            addCut(checked.certificate);
          } else {
            status = "uncertified_linear_result";
            result = checked;
            break;
          }
        }
        continue;
      }

      let worst = 0;
      for (let index = 1; index < cuts.length; index++) {
        if (values[index] / scales[index] > values[worst] / scales[worst]) worst = index;
      }
      const support = cuts[worst].coefficients.map((coefficient, index) => [index, coefficient])
        .filter(([, coefficient]) => coefficient !== 0)
        .sort((a, b) => Math.abs(b[1]) - Math.abs(a[1]))
        .slice(0, options.supportLimit ?? 16).map(([index]) => index);
      if (!support.length) { status = "constant_contradiction"; break; }
      let chosen = null;
      let bestDelta = Infinity;
      const considered = new Set();
      for (const left of support) {
        for (let right = 0; right < count; right++) {
          if (left === right) continue;
          const first = Math.min(left, right);
          const second = Math.max(left, right);
          const key = first * count + second;
          if (considered.has(key)) continue;
          considered.add(key);
          if (moves - tabu[key] < 5) continue;
          const change = labels[right] - labels[left];
          let delta = 0;
          for (let index = 0; index < cuts.length; index++) {
            const next = values[index] + change *
              (cuts[index].coefficients[left] - cuts[index].coefficients[right]);
            delta += cost(index, next) - cost(index, values[index]);
          }
          const oldDeviation = (labels[left] - original[left]) ** 2 +
            (labels[right] - original[right]) ** 2;
          const newDeviation = (labels[right] - original[left]) ** 2 +
            (labels[left] - original[right]) ** 2;
          delta += guidanceWeight * (newDeviation - oldDeviation);
          if (delta < bestDelta - 1e-10 ||
              (Math.abs(delta - bestDelta) <= 1e-10 && random() < 0.5)) {
            bestDelta = delta;
            chosen = { left, right, key, change };
          }
        }
      }
      if (!chosen) { status = "tabu_limit"; break; }
      const { left, right, key, change } = chosen;
      [labels[left], labels[right]] = [labels[right], labels[left]];
      tabu[key] = moves;
      for (let index = 0; index < cuts.length; index++) {
        values[index] += change *
          (cuts[index].coefficients[left] - cuts[index].coefficients[right]);
      }
      energy = values.reduce((sum, entry, index) => sum + cost(index, entry), 0);
      moves++;
      if (!best || energy < best.energy) best = { energy, labels: labels.slice(), move: moves };
      if (moves % (options.restartEvery ?? 2000) === 0) {
        labels = best.labels.slice();
        for (let step = 0; step < 4; step++) {
          const first = Math.floor(random() * count);
          const second = Math.floor(random() * count);
          [labels[first], labels[second]] = [labels[second], labels[first]];
        }
        recompute();
      }
    }
    return { status, target, seed: options.seed ?? 1, moves, gateCalls, lpCalls,
      original, labels, cuts, history, best, result };
  }

  return { cycleCut, search };
};
