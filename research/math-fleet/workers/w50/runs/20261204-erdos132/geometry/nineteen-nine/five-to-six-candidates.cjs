'use strict';

function compare(left, right) {
  if (!Array.isArray(left)) return left - right;
  for (let i = 0; i < Math.min(left.length, right.length); i++) {
    const difference = compare(left[i], right[i]);
    if (difference) return difference;
  }
  return left.length - right.length;
}

function pairs(n) {
  const result = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) result.push([i, j]);
  return result;
}

function matrix(word, n) {
  const result = Array.from({length: n}, () => Array(n).fill(-1));
  pairs(n).forEach(([i, j], edge) => result[i][j] = result[j][i] = Number(word[edge]));
  return result;
}

function normalize(word) {
  const names = Array(6).fill(-1);
  let used = 0, code = 0;
  for (const color of word) {
    if (names[color] < 0) names[color] = used++;
    code = code * 6 + names[color];
  }
  return code;
}

function canonical(word, n) {
  const distances = matrix(word, n), edgePairs = pairs(n);
  const colors = Math.max(...Array.from(word, Number)) + 1;
  function ranks(signatures) {
    const entries = signatures.map((value, index) => ({value, index})).sort((a, b) => compare(a.value, b.value));
    const result = Array(signatures.length);
    let rank = -1, previous;
    for (const entry of entries) {
      if (previous === undefined || compare(previous, entry.value) !== 0) rank++;
      result[entry.index] = rank;
      previous = entry.value;
    }
    return result;
  }
  function refine(initial) {
    let classes = initial;
    while (true) {
      const colorEdges = Array.from({length: colors}, () => []);
      for (const [i, j] of edgePairs) {
        const a = classes[i], b = classes[j];
        colorEdges[distances[i][j]].push(a < b ? [a, b] : [b, a]);
      }
      colorEdges.forEach(edges => edges.sort(compare));
      const colorRanks = ranks(colorEdges);
      const signatures = classes.map((group, i) => [group,
        classes.flatMap((other, j) => i === j ? [] : [[colorRanks[distances[i][j]], other]]).sort(compare)]);
      const updated = ranks(signatures);
      if (Math.max(...updated) === Math.max(...classes)) return classes;
      classes = updated;
    }
  }
  const stack = [refine(Array(n).fill(0))];
  let best, bestSites, bestColors, leaves = 0;
  while (stack.length) {
    const classes = stack.pop(), count = Math.max(...classes) + 1;
    if (count === n) {
      const sites = Array(n);
      classes.forEach((group, vertex) => sites[group] = vertex);
      const names = Array(6).fill(-1);
      let used = 0;
      const candidate = edgePairs.map(([i, j]) => {
        const color = distances[sites[i]][sites[j]];
        if (names[color] < 0) names[color] = used++;
        return names[color];
      });
      leaves++;
      if (best === undefined || compare(candidate, best) < 0) {
        best = candidate;
        bestSites = sites;
        bestColors = names;
      }
      continue;
    }
    const sizes = Array(count).fill(0);
    classes.forEach(group => sizes[group]++);
    const selected = sizes.findIndex(size => size > 1);
    for (let vertex = 0; vertex < n; vertex++) if (classes[vertex] === selected) {
      const individualized = classes.map((group, other) =>
        group + Number(group > selected || (group === selected && other !== vertex)));
      stack.push(refine(individualized));
    }
  }
  const inverse = Array(6).fill(-1);
  bestColors.forEach((renamed, color) => { if (renamed >= 0) inverse[renamed] = color; });
  const unused = Array.from({length: 6}, (_, color) => color).filter(color => !inverse.includes(color));
  for (let color = 0; color < 6; color++) if (inverse[color] < 0) inverse[color] = unused.shift();
  return {word: best.join(''), sites: bestSites, colors: inverse, leaves};
}

function fiveAllowed(patterns) {
  function permutations(n) {
    if (!n) return [[]];
    return permutations(n - 1).flatMap(row => Array.from({length: n}, (_, i) =>
      [...row.slice(0, i), n - 1, ...row.slice(i)]));
  }
  const orders = permutations(5), edges = pairs(5), result = new Set();
  for (const word of patterns) {
    const distances = matrix(word, 5);
    for (const order of orders) result.add(normalize(edges.map(([i, j]) => distances[order[i]][order[j]])));
  }
  return result;
}

function rootCandidates(core, allowed) {
  const old = matrix(core, 5);
  const local = [];
  for (let omitted = 0; omitted < 5; omitted++) {
    const pins = Array.from({length: 5}, (_, i) => i).filter(i => i !== omitted);
    const table = new Uint8Array(1296);
    for (let code = 0; code < 1296; code++) {
      let rest = code;
      const spokes = Array(4);
      for (let i = 3; i >= 0; i--) { spokes[i] = rest % 6; rest = Math.floor(rest / 6); }
      const word = [];
      for (let i = 0; i < 4; i++) {
        for (let j = i + 1; j < 4; j++) word.push(old[pins[i]][pins[j]]);
        word.push(spokes[i]);
      }
      table[code] = Number(allowed.has(normalize(word)));
    }
    local.push({pins, table});
  }
  const spokes = Array(5).fill(0), candidates = new Map();
  let completeExtensions = 0, rejectedFourSpokes = 0, rejectedFinalSpokes = 0;
  function localCode(pins) {
    let code = 0;
    for (const pin of pins) code = code * 6 + spokes[pin];
    return code;
  }
  function visit(depth, used) {
    if (depth === 4 && !local[4].table[localCode(local[4].pins)]) {
      rejectedFourSpokes++;
      return;
    }
    if (depth === 5) {
      if (local.some(frame => !frame.table[localCode(frame.pins)])) {
        rejectedFinalSpokes++;
        return;
      }
      completeExtensions++;
      const word = [];
      for (let i = 0; i < 5; i++) {
        for (let j = i + 1; j < 5; j++) word.push(old[i][j]);
        word.push(spokes[i]);
      }
      const target = canonical(word, 6);
      if (!candidates.has(target.word)) candidates.set(target.word, {
        spokes: spokes.join(''), sites: target.sites, colors: target.colors});
      return;
    }
    for (let color = 0; color < Math.min(used + 1, 6); color++) {
      spokes[depth] = color;
      visit(depth + 1, Math.max(used, color + 1));
    }
  }
  visit(0, Math.max(...core) + 1);
  return {candidates: [...candidates], counts: {
    completeExtensions, distinctCandidates: candidates.size, rejectedFourSpokes, rejectedFinalSpokes}};
}

module.exports = {compare, pairs, matrix, normalize, canonical, fiveAllowed, rootCandidates};
