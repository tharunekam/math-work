import { fixedOrderLp } from "./fixed-order-lp.mjs";

export const makeSequenceLpSearch = (solver) => {
  function evaluate(first, second, weights, side) {
    const count = first.length;
    const rank = new Int16Array(count);
    second.forEach((index, position) => { rank[index] = position; });
    const xValues = new Float64Array(count + 1);
    const yValues = new Float64Array(count + 1);
    const xParents = new Int16Array(count + 1).fill(-1);
    const yParents = new Int16Array(count + 1).fill(-1);
    const x = new Float64Array(count);
    const y = new Float64Array(count);
    const parentX = new Int16Array(count).fill(-1);
    const parentY = new Int16Array(count).fill(-1);
    let width = 0;
    let height = 0;
    let endX = first[0];
    let endY = first[0];
    let penalty = 0;
    for (const index of first) {
      const horizontal = rank[index] + 1;
      const vertical = count + 1 - horizontal;
      for (let node = horizontal - 1; node > 0; node -= node & -node) {
        if (xValues[node] > x[index]) { x[index] = xValues[node]; parentX[index] = xParents[node]; }
      }
      for (let node = vertical - 1; node > 0; node -= node & -node) {
        if (yValues[node] > y[index]) { y[index] = yValues[node]; parentY[index] = yParents[node]; }
      }
      const right = x[index] + weights[index];
      const top = y[index] + weights[index];
      for (let node = horizontal; node <= count; node += node & -node) {
        if (right > xValues[node]) { xValues[node] = right; xParents[node] = index; }
      }
      for (let node = vertical; node <= count; node += node & -node) {
        if (top > yValues[node]) { yValues[node] = top; yParents[node] = index; }
      }
      if (right > width) { width = right; endX = index; }
      if (top > height) { height = top; endY = index; }
      penalty += Math.max(0, right - side) + Math.max(0, top - side);
    }
    const excessX = Math.max(0, width - side);
    const excessY = Math.max(0, height - side);
    const frontier = new Set();
    if (excessX) for (let index = endX; index !== -1; index = parentX[index]) frontier.add(index);
    if (excessY) for (let index = endY; index !== -1; index = parentY[index]) frontier.add(index);
    return { width, height, x: Array.from(x), y: Array.from(y),
      score: excessX + excessY + 0.16 * Math.max(excessX, excessY) + 0.07 * penalty,
      frontier: [...frontier] };
  }

  function graph(first, second) {
    const count = first.length;
    const rank = Array(count);
    second.forEach((index, position) => { rank[index] = position; });
    const xEdges = Array.from({ length: count }, () => []);
    const yEdges = Array.from({ length: count }, () => []);
    for (let i = 0; i < count; i++) {
      for (let j = i + 1; j < count; j++) {
        const before = first[i];
        const after = first[j];
        (rank[before] < rank[after] ? xEdges : yEdges)[before].push(after);
      }
    }
    return { xEdges, yEdges, xOrder: first.slice(), yOrder: first.slice() };
  }

  function search(side, poses, options = {}) {
    const labels = poses.map(tile => tile[0]);
    const weights = labels.map(label => label + 0.5);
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
    const integer = limit => Math.floor(random() * limit);
    const improvements = [];
    const lpStatuses = {};
    const lpExamples = [];
    const checked = new Set();
    let lpCalls = 0;
    let accepted = 0;
    let result = null;
    let iteration = 0;
    const epochLength = options.epochLength ?? 10000;
    for (; iteration < (options.iterations ?? 100000) && !result; iteration++) {
      const candidateFirst = first.slice();
      const candidateSecond = second.slice();
      const chosen = current.frontier.length && random() < 0.70 ?
        current.frontier[integer(current.frontier.length)] : integer(count);
      const permutation = random() < 0.5 ? candidateFirst : candidateSecond;
      const other = permutation === candidateFirst ? candidateSecond : candidateFirst;
      const from = permutation.indexOf(chosen);
      const to = random() < 0.75 ?
        Math.max(0, Math.min(count - 1, from + (random() < 0.5 ? -1 : 1) * (1 + integer(7)))) :
        integer(count);
      if (from === to) continue;
      const displaced = permutation[to];
      const choice = random();
      if (choice < 0.30) {
        [permutation[from], permutation[to]] = [permutation[to], permutation[from]];
      } else if (choice < 0.65) {
        permutation.splice(from, 1);
        permutation.splice(to, 0, chosen);
      } else if (choice < 0.83) {
        [permutation[from], permutation[to]] = [permutation[to], permutation[from]];
        const otherFrom = other.indexOf(chosen);
        const otherTo = other.indexOf(displaced);
        [other[otherFrom], other[otherTo]] = [other[otherTo], other[otherFrom]];
      } else if (choice < 0.95) {
        const left = Math.min(from, to);
        const right = Math.max(from, to);
        const reversed = permutation.slice(left, right + 1).reverse();
        permutation.splice(left, reversed.length, ...reversed);
      } else {
        permutation.splice(from, 1);
        permutation.splice(to, 0, chosen);
        other.splice(other.indexOf(chosen), 1);
        other.splice(integer(count), 0, chosen);
      }
      const candidate = evaluate(candidateFirst, candidateSecond, weights, side);
      const epoch = Math.floor(iteration / epochLength);
      const temperature = (8 + (epoch % 5) * 2) * Math.exp(-5 * (iteration % epochLength) / epochLength);
      if (candidate.score <= current.score || random() < Math.exp((current.score - candidate.score) / temperature)) {
        accepted++;
        first = candidateFirst;
        second = candidateSecond;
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
            lpStatuses[exact.status] = (lpStatuses[exact.status] || 0) + 1;
            if (lpExamples.length < 16 || exact.status.includes("diagnostic")) lpExamples.push({ iteration, result: exact });
            if (exact.status === "packing") result = exact;
          }
        }
      }
      if (iteration > 0 && iteration % epochLength === 0) {
        const seed = random() < 0.90 ? best : initial;
        first = seed.first.slice();
        second = seed.second.slice();
        current = evaluate(first, second, weights, side);
      }
    }
    return { side, seed: options.seed ?? 1, iterations: iteration, accepted, best,
      improvements, lpCalls, lpStatuses, lpExamples, result };
  }

  return { evaluate, graph, search };
};

export const sequenceLpSearch = makeSequenceLpSearch(fixedOrderLp);
