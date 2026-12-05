// Independent exact prolongation audit for C_002=C_112=1, C_222=3.
// Run with Node.js. Every matrix entry and determinant is an exact integer.
"use strict";
function triples(n) {
  const result = [];
  for (let i = 0; i < n; i++)
    for (let j = i; j < n; j++)
      for (let k = j; k < n; k++) result.push([i, j, k]);
  return result;
}

const cubicTriples = triples(3);
const basis = [];
for (let derivative = 0; derivative < 3; derivative++)
  for (const triple of cubicTriples) basis.push([derivative, ...triple]);

function sameTriple(i, j, k, target) {
  return [i, j, k].sort((a, b) => a - b).join(",") === target.join(",");
}

function determinant(matrix) {
  const a = matrix.map(row => row.map(BigInt));
  let previous = 1n;
  let sign = 1n;
  for (let column = 0; column < a.length - 1; column++) {
    let pivotRow = column;
    while (pivotRow < a.length && a[pivotRow][column] === 0n) pivotRow++;
    if (pivotRow === a.length) return 0n;
    if (pivotRow !== column) {
      [a[pivotRow], a[column]] = [a[column], a[pivotRow]];
      sign = -sign;
    }
    const pivot = a[column][column];
    for (let row = column + 1; row < a.length; row++)
      for (let j = column + 1; j < a.length; j++) {
        const numerator = pivot * a[row][j] - a[row][column] * a[column][j];
        if (numerator % previous !== 0n) throw Error("nonexact Bareiss division");
        a[row][j] = numerator / previous;
      }
    for (let row = column + 1; row < a.length; row++) a[row][column] = 0n;
    previous = pivot;
  }
  return sign * a.at(-1).at(-1);
}

function applyCubic(coefficients, u, v) {
  return [0,1,2].map(output => u.reduce((sum, ui, i) =>
    sum + v.reduce((inner, vj, j) =>
      inner + ui * vj * coefficients[cubicTriples.findIndex(t => sameTriple(output,i,j,t))],
      0n), 0n));
}
function quartic(C, J, v) {
  const applyJ = (direction, u, w) => {
    const coefficients = cubicTriples.map((_, i) =>
      direction.reduce((sum, entry, k) => sum + entry * J[k * cubicTriples.length + i], 0n));
    return applyCubic(coefficients, u, w);
  };
  const F = applyCubic(C, v, v);
  const G = applyJ(v, v, v);
  const first = applyCubic(C, v, G);
  const second = applyJ(F, v, v);
  const third = applyJ(v, v, F);
  return first.map((entry, i) => 2n * entry + 5n * second[i] - 4n * third[i]);
}

function independentRows(matrix, prime = 1009) {
  const pivots = new Map();
  const selected = [];
  const mod = value => (value % prime + prime) % prime;
  function inverse(value) {
    for (let candidate = 1; candidate < prime; candidate++)
      if (mod(value * candidate) === 1) return candidate;
    throw Error("noninvertible pivot");
  }
  for (let index = 0; index < matrix.length; index++) {
    let row = matrix[index].map(value => mod(Number(value % BigInt(prime))));
    for (let column = 0; column < row.length; column++) {
      if (row[column] === 0) continue;
      if (pivots.has(column)) {
        const multiple = row[column];
        const pivot = pivots.get(column);
        row = row.map((value, j) => mod(value - multiple * pivot[j]));
      } else {
        const scale = inverse(row[column]);
        pivots.set(column, row.map(value => mod(value * scale)));
        selected.push(index);
        break;
      }
    }
  }
  return { selected, columns: [...pivots.keys()] };
}

const C = cubicTriples.map(triple => {
  const key = triple.join(",");
  if (key === "0,0,2" || key === "1,1,2") return 1n;
  return key === "2,2,2" ? 3n : 0n;
});
const kernel = [0,-1,0,0,0,0,-3,0,-1,0,3,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0].map(BigInt);
const points = [];
for (let x = -2; x <= 2; x++)
  for (let y = -2; y <= 2; y++)
    for (let z = -2; z <= 2; z++) points.push([x,y,z].map(BigInt));
const firstRows = [];
for (const point of points) {
  const columns = basis.map((_, index) => {
    const unit = Array(30).fill(0n);
    unit[index] = 1n;
    return quartic(C, unit, point);
  });
  for (let output = 0; output < 3; output++)
    firstRows.push(columns.map(column => column[output]));
}
for (const row of firstRows)
  if (row.reduce((sum, value, j) => sum + value * kernel[j], 0n) !== 0n)
    throw Error("first-jet kernel identity");
const first = independentRows(firstRows);
if (first.selected.length !== 29) throw Error("first-jet rank");
const firstMinor = determinant(first.selected.map(row => first.columns.map(column => firstRows[row][column])));
if (firstMinor === 0n) throw Error("zero first-jet minor");

const derivativePairs = [];
for (let a = 0; a < 3; a++)
  for (let b = a; b < 3; b++) derivativePairs.push([a,b]);
const pairIndex = (a,b) => derivativePairs.findIndex(pair =>
  pair[0] === Math.min(a,b) && pair[1] === Math.max(a,b));
const secondRows = [];
const augmentedRows = [];
const rowLabels = [];
for (let direction = 0; direction < 3; direction++)
  for (let pointIndex = 0; pointIndex < points.length; pointIndex++) {
    const prolonged = quartic(kernel.slice(direction*10, direction*10+10), kernel, points[pointIndex]);
    for (let output = 0; output < 3; output++) {
      const firstRow = firstRows[pointIndex*3+output];
      const row = Array(60).fill(0n);
      for (let derivative = 0; derivative < 3; derivative++)
        for (let triple = 0; triple < 10; triple++)
          row[pairIndex(direction,derivative)*10+triple] += firstRow[derivative*10+triple];
      secondRows.push(row);
      augmentedRows.push([...row, -prolonged[output]]);
      rowLabels.push([direction, points[pointIndex].map(Number), output]);
    }
  }
const second = independentRows(secondRows);
const augmented = independentRows(augmentedRows);
if (second.selected.length !== 60 || augmented.selected.length !== 61)
  throw Error("symmetric-second-jet rank");
const secondMinor = determinant(second.selected.map(row => secondRows[row]));
const augmentedMinor = determinant(augmented.selected.map(row => augmentedRows[row]));
if (secondMinor === 0n || augmentedMinor === 0n) throw Error("zero prolongation minor");

console.log(JSON.stringify({
  status:"passed",
  arithmetic:"exact BigInt; rank selection over F1009 followed by exact integer determinants",
  first_jet_columns:basis,
  second_jet_columns:derivativePairs.flatMap(pair => cubicTriples.map(triple => [...pair,...triple])),
  kernel:kernel.map(Number),
  rank_first:first.selected.length,
  rank_symmetric_second:second.selected.length,
  rank_augmented:augmented.selected.length,
  first_minor:{
    rows:first.selected, columns:first.columns, determinant:String(firstMinor)
  },
  second_minor:{
    row_labels:second.selected.map(index => rowLabels[index]), determinant:String(secondMinor)
  },
  augmented_minor:{
    row_labels:augmented.selected.map(index => rowLabels[index]), determinant:String(augmentedMinor)
  }
},null,2));
