'use strict';

// A common positive margin realizes strict homogeneous inequalities. Integer
// determinant pivots and Bland's rule keep all infeasibility decisions exact.
function feasible(rows, dimension, maxPivots = 200) {
  function gcd(x, y) {
    x = Math.abs(x);
    y = Math.abs(y);
    while (y) [x, y] = [y, x % y];
    return x;
  }
  const unique = new Map();
  for (const {a: raw, strict} of rows) {
    const divisor = raw.reduce(gcd, 0) || 1;
    const a = raw.map(x => x / divisor);
    if (a.every(x => x <= 0)) {
      if (strict || a.some(x => x < 0)) {
        const certificate = [{weight: '1', a, strict}];
        if (!strict) {
          const k = a.findIndex(x => x < 0), unit = Array(dimension).fill(0);
          unit[k] = 1;
          certificate.push({weight: String(-a[k]), a: unit, strict: true});
        }
        return {feasible: false, rule: 'one-row', pivots: 0, certificate};
      }
      continue;
    }
    if (a.every(x => x >= 0)) continue;
    const key = a.join(',');
    unique.set(key, {a, strict: !!strict || !!unique.get(key)?.strict});
  }
  const constraints = [...unique.values()];
  for (let k = 0; k < dimension; k++) {
    const a = Array(dimension).fill(0);
    a[k] = 1;
    constraints.push({a, strict: true});
  }
  const variables = dimension + 1, rowCount = constraints.length + 1;
  const basic = Array.from({length: rowCount}, (_, i) => variables + i);
  const nonbasic = Array.from({length: variables}, (_, i) => i);
  const tableau = constraints.map(({a, strict}) => [...a.map(x => BigInt(-x)), BigInt(strict), 0n]);
  tableau.push([...Array(dimension).fill(0n), 1n, 1n]); // margin at most one
  tableau.push([...Array(dimension).fill(0n), -1n, 0n]); // maximize the margin
  let denominator = 1n;
  function pivot(r, c) {
    const p = tableau[r][c], sign = p < 0n ? -1n : 1n;
    const row = tableau[r].slice(), column = tableau.map(v => v[c]);
    for (let i = 0; i <= rowCount; i++) {
      if (i === r) continue;
      for (let j = 0; j <= variables; j++) {
        if (j === c) continue;
        const numerator = sign * (tableau[i][j] * p - column[i] * row[j]);
        if (numerator % denominator !== 0n) throw Error('nonintegral determinant pivot');
        tableau[i][j] = numerator / denominator;
      }
      tableau[i][c] = -sign * column[i];
    }
    for (let j = 0; j <= variables; j++) if (j !== c) tableau[r][j] = sign * row[j];
    tableau[r][c] = sign * denominator;
    denominator = sign * p;
    [basic[r], nonbasic[c]] = [nonbasic[c], basic[r]];
  }
  for (let count = 0; count <= maxPivots; count++) {
    let entering = -1;
    for (let j = 0; j < variables; j++) {
      if (tableau[rowCount][j] < 0n && (entering < 0 || nonbasic[j] < nonbasic[entering])) entering = j;
    }
    if (entering < 0) {
      if (tableau[rowCount][variables] > 0n) {
        const gaps = Array(dimension).fill(0n);
        for (let i = 0; i < rowCount; i++) if (basic[i] < dimension) gaps[basic[i]] = tableau[i][variables];
        if (gaps.some(x => x <= 0n)) throw Error('nonpositive feasible gap');
        return {feasible: true, rule: 'joint-cone', pivots: count, witness: gaps.map(String)};
      }
      // Read the dual multipliers from nonbasic slack reduced costs and verify
      // their linear combination independently of the pivot history.
      const sum = Array(dimension).fill(0n), certificate = [];
      let strictWeight = 0n;
      for (let j = 0; j < variables; j++) {
        const rowIndex = nonbasic[j] - variables, weight = tableau[rowCount][j];
        if (rowIndex < 0 || weight === 0n) continue;
        if (rowIndex >= constraints.length || weight < 0n) throw Error('invalid dual slack weight');
        const row = constraints[rowIndex];
        if (row.strict) strictWeight += weight;
        for (let k = 0; k < dimension; k++) sum[k] += weight * BigInt(row.a[k]);
        certificate.push({weight: weight.toString(), a: row.a, strict: row.strict});
      }
      if (strictWeight <= 0n || sum.some(x => x > 0n)) throw Error('invalid dual certificate');
      return {feasible: false, rule: 'joint-cone', pivots: count, certificate};
    }
    if (count === maxPivots) return {feasible: null, rule: 'pivot-cap', pivots: count};
    let leaving = -1;
    for (let i = 0; i < rowCount; i++) {
      if (tableau[i][entering] <= 0n) continue;
      if (leaving < 0) { leaving = i; continue; }
      const difference = tableau[i][variables] * tableau[leaving][entering]
        - tableau[leaving][variables] * tableau[i][entering];
      if (difference < 0n || (difference === 0n && basic[i] < basic[leaving])) leaving = i;
    }
    if (leaving < 0) throw Error('unbounded margin despite unit cap');
    pivot(leaving, entering);
  }
  throw Error('unreachable pivot loop exit');
}
module.exports = {feasible};
