// Compute the determinant of an integer matrix by fraction-free Bareiss elimination.
function determinant(matrix) {
  const a = matrix.map(row => [...row]);
  let previousPivot = 1n;
  let sign = 1n;
  for (let column = 0; column + 1 < a.length; column++) {
    if (a[column][column] === 0n) {
      let nextRow = column + 1;
      while (nextRow < a.length && a[nextRow][column] === 0n) nextRow++;
      if (nextRow === a.length) return 0n;
      [a[column], a[nextRow]] = [a[nextRow], a[column]];
      sign = -sign;
    }
    const pivot = a[column][column];
    for (let row = column + 1; row < a.length; row++) {
      for (let j = column + 1; j < a.length; j++) {
        const numerator = pivot * a[row][j] - a[row][column] * a[column][j];
        if (numerator % previousPivot !== 0n) throw Error("Nonexact Bareiss division");
        a[row][j] = numerator / previousPivot;
      }
      a[row][column] = 0n;
    }
    previousPivot = pivot;
  }
  return sign * a[a.length - 1][a.length - 1];
}

function check(x, y) {
  const coefficients = [5n, -12n*y, 0n, -10n*x**5n, 0n, 0n, x**10n];
  const derivative = coefficients.slice(0, 6).map((a,i) => BigInt(6-i) * a);
  const matrix = Array.from({length:11}, () => Array(11).fill(0n));
  for (let i=0; i<5; i++) coefficients.forEach((a,j) => {matrix[i][i+j] = a});
  for (let i=0; i<6; i++) derivative.forEach((a,j) => {matrix[i+5][i+j] = a});
  const actual = determinant(matrix);
  const expected = -64n * 30n**6n * x**40n * (x**5n + y**3n)**2n;
  if (actual !== expected) throw Error("Resultant mismatch at x=" + x + ", y=" + y);
}

let count = 0;
for (let x = -24; x <= 24; x++) {
  for (let y = -24; y <= 24; y++) {
    check(BigInt(x), BigInt(y));
    count++;
  }
}
const additional = [
  [2755n, 16n],
  [31n**16n + 1n, -(19n**9n)],
  [11n**22n, -(23n**13n)],
];
for (const [x,y] of additional) {
  check(x,y);
  count++;
}
console.log(count + " scalar discriminants confirmed");
