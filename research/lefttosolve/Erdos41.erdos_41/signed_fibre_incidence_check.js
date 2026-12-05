"use strict";

function audit(k) {
  if (k !== 2 && k !== 3) throw new Error("the integer minor check supports k=2,3");
  let patterns = 0, selectedSubsets = 0, perfect = 0, imperfect = 0;
  let maxProperNumerator = -Infinity, maxFullPerfectNumerator = -Infinity;
  let equalityExample = null;
  function inspect(columns) {
    patterns++;
    const n = columns.length;
    const isPerfect = n === 3 * k;
    if (isPerfect) perfect++;
    else imperfect++;
    const vectors = columns.map(col => col.slice(0, k - 1).map(x => x - col[k - 1]));
    for (let mask = 0; mask < (1 << n); mask++) {
      let size = 0, rank = 0, first = null;
      for (let i = 0; i < n; i++) {
        if (!(mask & (1 << i))) continue;
        size++;
        const v = vectors[i];
        if (!v.some(x => x !== 0)) continue;
        if (first === null) { first = v; rank = 1; }
        else if (k === 3 && first[0] * v[1] !== first[1] * v[0]) rank = 2;
      }
      selectedSubsets++;
      const numerator = (k - 1) * size - (3 * k - 1) * rank;
      if (isPerfect && size === n) {
        if (numerator !== k - 1) throw new Error("wrong complete deficit");
        maxFullPerfectNumerator = Math.max(maxFullPerfectNumerator, numerator);
      } else {
        if (numerator > 0) throw new Error("imperfect or proper subset has positive deficit");
        maxProperNumerator = Math.max(maxProperNumerator, numerator);
        if (size > 0 && numerator === 0 && equalityExample === null) {
          equalityExample = {columns: columns.map(x => x.slice()), mask, size, rank};
        }
      }
    }
  }

  for (let repeats = 0; repeats < (1 << k); repeats++) {
    const columns = [], positiveOwner = [];
    for (let j = 0; j < k; j++) {
      const repeated = !!(repeats & (1 << j));
      for (let n = 0; n < (repeated ? 1 : 2); n++) {
        const v = Array(k).fill(0);
        v[j] = repeated ? 2 : 1;
        columns.push(v);
        positiveOwner.push(j);
      }
    }
    const used = new Set();
    function assignNegative(j) {
      if (j === k) { inspect(columns); return; }
      const own = Array(k).fill(0);
      own[j] = -1;
      columns.push(own);
      assignNegative(j + 1);
      columns.pop();
      for (let a = 0; a < positiveOwner.length; a++) {
        if (positiveOwner[a] === j || used.has(a)) continue;
        used.add(a);
        columns[a][j] = -1;
        assignNegative(j + 1);
        columns[a][j] = 0;
        used.delete(a);
      }
    }
    assignNegative(0);
  }
  return {k, patterns, perfect, imperfect, selectedSubsets, maxProperNumerator,
    maxFullPerfectNumerator, equalityExample};
}

if (typeof require !== "undefined" && require.main === module) {
  console.log(JSON.stringify([audit(2), audit(3)], null, 2));
}
