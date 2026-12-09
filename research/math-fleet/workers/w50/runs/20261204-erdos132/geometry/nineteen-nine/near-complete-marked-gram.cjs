'use strict';
const {gramSpan} = require('./marked-convex-gram-span.cjs');

function nearCompleteGram(n, maxSites = 6) {
  const edge = Array.from({length: n}, () => []);
  let serial = 0;
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) edge[a][b] = edge[b][a] = serial++;
  }
  const cache = new Map();
  function population(mask) {
    let count = 0;
    for (; mask; mask &= mask - 1) count++;
    return count;
  }
  function check(word, size) {
    const levels = [...new Set(word)].sort((a, b) => a - b);
    const key = word.map(value => levels.indexOf(value)).join('');
    let ok = cache.get(key);
    if (ok === undefined) {
      ok = gramSpan(word, size);
      if (cache.size < 100000) cache.set(key, ok);
    }
    return ok;
  }
  return domains => {
    let changed = false;
    function visit(vertices, start, unassigned) {
      const open = unassigned.filter(index => domains[index] & (domains[index] - 1));
      if (vertices.length >= 5) {
        const choices = open.reduce((total, index) => total * population(domains[index]), 1);
        if (open.length <= 1 || choices <= 9) {
          const indices = [];
          for (let a = 0; a < vertices.length; a++) {
            for (let b = a + 1; b < vertices.length; b++) {
              indices.push(edge[vertices[a]][vertices[b]]);
            }
          }
          const word = indices.map(index => 31 - Math.clz32(domains[index]));
          const positions = open.map(index => indices.indexOf(index));
          const support = open.map(() => 0);
          const picked = [];
          let found = false;
          function enumerate(depth) {
            if (depth === open.length) {
              if (check(word, vertices.length)) {
                found = true;
                for (let index = 0; index < open.length; index++) {
                  support[index] |= picked[index];
                }
              }
              return;
            }
            for (let mask = domains[open[depth]]; mask; mask &= mask - 1) {
              const bit = mask & -mask;
              picked[depth] = bit;
              word[positions[depth]] = 31 - Math.clz32(bit);
              enumerate(depth + 1);
            }
          }
          enumerate(0);
          if (!found) return false;
          for (let index = 0; index < open.length; index++) {
            if (support[index] !== domains[open[index]]) {
              domains[open[index]] = support[index];
              changed = true;
            }
          }
        }
        if (vertices.length === maxSites) return true;
      }
      for (let vertex = start; vertex < n; vertex++) {
        const missing = open.filter(index => domains[index] & (domains[index] - 1));
        for (const old of vertices) {
          const index = edge[old][vertex], mask = domains[index];
          if (mask & (mask - 1)) missing.push(index);
        }
        // A five-pin two-open-pair check enumerates at most nine assignments.
        const maximumOpen = vertices.length + 1 >= 6 ? 1 : 2;
        if (missing.length <= maximumOpen &&
            !visit([...vertices, vertex], vertex + 1, missing)) return false;
      }
      return true;
    }
    return visit([], 0, []) ?
      {ok: true, changed} : {ok: false, rule: 'near-complete-marked-Gram'};
  };
}
module.exports = {nearCompleteGram};
