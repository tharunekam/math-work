export const sequenceFactory = solver => {
  function evaluate(first, second, weights, side) {
    const count = first.length;
    const rank = new Int16Array(count);
    second.forEach((tile, position) => rank[tile] = position);
    const xTree = new Float64Array(count + 1);
    const yTree = new Float64Array(count + 1);
    const xPrevious = new Int16Array(count + 1).fill(-1);
    const yPrevious = new Int16Array(count + 1).fill(-1);
    const x = new Float64Array(count);
    const y = new Float64Array(count);
    const xParent = new Int16Array(count).fill(-1);
    const yParent = new Int16Array(count).fill(-1);
    let width = 0, height = 0, endX = first[0], endY = first[0], penalty = 0;
    for (const tile of first) {
      const horizontal = rank[tile] + 1;
      const vertical = count + 1 - horizontal;
      for (let index = horizontal - 1; index > 0; index -= index & -index) {
        if (xTree[index] > x[tile]) {
          x[tile] = xTree[index];
          xParent[tile] = xPrevious[index];
        }
      }
      for (let index = vertical - 1; index > 0; index -= index & -index) {
        if (yTree[index] > y[tile]) {
          y[tile] = yTree[index];
          yParent[tile] = yPrevious[index];
        }
      }
      const right = x[tile] + weights[tile];
      const top = y[tile] + weights[tile];
      for (let index = horizontal; index <= count; index += index & -index) {
        if (right > xTree[index]) { xTree[index] = right; xPrevious[index] = tile; }
      }
      for (let index = vertical; index <= count; index += index & -index) {
        if (top > yTree[index]) { yTree[index] = top; yPrevious[index] = tile; }
      }
      if (right > width) { width = right; endX = tile; }
      if (top > height) { height = top; endY = tile; }
      penalty += Math.max(0, right - side) + Math.max(0, top - side);
    }
    const excessX = Math.max(0, width - side);
    const excessY = Math.max(0, height - side);
    const frontier = new Set();
    if (excessX) for (let tile = endX; tile !== -1; tile = xParent[tile]) frontier.add(tile);
    if (excessY) for (let tile = endY; tile !== -1; tile = yParent[tile]) frontier.add(tile);
    return { width, height, x: Array.from(x), y: Array.from(y),
      score: excessX + excessY + 0.16 * Math.max(excessX, excessY) + 0.07 * penalty,
      frontier: [...frontier] };
  }

  function graph(first, second) {
    const count = first.length, rank = Array(count);
    second.forEach((tile, position) => rank[tile] = position);
    const xEdges = Array.from({ length: count }, () => []);
    const yEdges = Array.from({ length: count }, () => []);
    for (let before = 0; before < count; before++) {
      for (let after = before + 1; after < count; after++) {
        const left = first[before], right = first[after];
        (rank[left] < rank[right] ? xEdges : yEdges)[left].push(right);
      }
    }
    return { xEdges, yEdges, xOrder: first.slice(), yOrder: first.slice() };
  }

  function search(side, poses, options = {}) {
    const labels = poses.map(tile => tile[0]);
    const weights = labels.map(label => label + (options.minimumDimensions ? 0 : 0.5));
    const count = poses.length;
    const centers = poses.map(([, x, y, width, height]) => [x + width / 2, y + height / 2]);
    const indices = Array.from({ length: count }, (_, index) => index);
    let first = options.first?.slice() ?? indices.slice().sort((a, b) =>
      centers[a][0] + centers[a][1] - centers[b][0] - centers[b][1] || a - b);
    let second = options.second?.slice() ?? indices.slice().sort((a, b) =>
      centers[a][0] - centers[a][1] - centers[b][0] + centers[b][1] || a - b);
    const initial = { first: first.slice(), second: second.slice() };
    let current = evaluate(first, second, weights, side);
    let best = { ...current, first: first.slice(), second: second.slice() };
    let randomState = (options.seed ?? 1) >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    const integer = maximum => Math.floor(random() * maximum);
    const improvements = [], lpStatuses = {}, lpExamples = [], checked = new Set();
    let lpCalls = 0, accepted = 0, result = null, iteration = 0;
    const epochLength = options.epochLength ?? 10000;
    for (; iteration < (options.iterations ?? 100000) && !result; iteration++) {
      const nextFirst = first.slice(), nextSecond = second.slice();
      const chosen = current.frontier.length && random() < 0.70 ?
        current.frontier[integer(current.frontier.length)] : integer(count);
      const permutation = random() < 0.5 ? nextFirst : nextSecond;
      const other = permutation === nextFirst ? nextSecond : nextFirst;
      const from = permutation.indexOf(chosen);
      const to = random() < 0.75 ?
        Math.max(0, Math.min(count - 1, from + (random() < 0.5 ? -1 : 1) * (1 + integer(7)))) :
        integer(count);
      if (from === to) continue;
      const displaced = permutation[to], choice = random();
      if (choice < 0.30) {
        [permutation[from], permutation[to]] = [permutation[to], permutation[from]];
      } else if (choice < 0.65) {
        permutation.splice(from, 1);
        permutation.splice(to, 0, chosen);
      } else if (choice < 0.83) {
        [permutation[from], permutation[to]] = [permutation[to], permutation[from]];
        const left = other.indexOf(chosen), right = other.indexOf(displaced);
        [other[left], other[right]] = [other[right], other[left]];
      } else if (choice < 0.95) {
        const left = Math.min(from, to), right = Math.max(from, to);
        const reversed = permutation.slice(left, right + 1).reverse();
        permutation.splice(left, reversed.length, ...reversed);
      } else {
        permutation.splice(from, 1);
        permutation.splice(to, 0, chosen);
        other.splice(other.indexOf(chosen), 1);
        other.splice(integer(count), 0, chosen);
      }
      const candidate = evaluate(nextFirst, nextSecond, weights, side);
      const epoch = Math.floor(iteration / epochLength);
      const temperature = (8 + (epoch % 5) * 2) *
        Math.exp(-5 * (iteration % epochLength) / epochLength);
      if (candidate.score <= current.score ||
          random() < Math.exp((current.score - candidate.score) / temperature)) {
        accepted++;
        first = nextFirst;
        second = nextSecond;
        current = candidate;
        let improved = false;
        if (current.score < best.score) {
          best = { ...current, first: first.slice(), second: second.slice() };
          improvements.push({ iteration, width: best.width, height: best.height, score: best.score });
          improved = true;
        }
        if ((improved || iteration % 100 === 0) &&
            current.width <= side + 8 && current.height <= side + 8) {
          const key = first.join(",") + "|" + second.join(",");
          if (!checked.has(key)) {
            if (checked.size > 4096) checked.clear();
            checked.add(key);
            const exact = solver.solve(side, poses, { graph: graph(first, second), cutLimit: 256 });
            lpCalls++;
            lpStatuses[exact.status] = (lpStatuses[exact.status] ?? 0) + 1;
            if (lpExamples.length < 16 || exact.status.includes("diagnostic")) {
              lpExamples.push({ iteration, result: exact });
            }
            if (exact.status === "packing") result = exact;
          }
        }
      }
      if (iteration > 0 && iteration % epochLength === 0) {
        const start = random() < 0.90 ? best : initial;
        first = start.first.slice();
        second = start.second.slice();
        current = evaluate(first, second, weights, side);
      }
    }
    return { side, seed: options.seed ?? 1, iterations: iteration, accepted, best,
      improvements, lpCalls, lpStatuses, lpExamples, result };
  }
  return { evaluate, graph, search };
};
