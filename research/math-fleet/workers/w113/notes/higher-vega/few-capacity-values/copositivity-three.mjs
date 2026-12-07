export function binaryCopositive(a, b, c) {
  return a >= 0n && c >= 0n && (b >= 0n || b * b <= a * c);
}

function testPivot(a, b, c, d, e, f) {
  if (b >= 0n && c >= 0n) return a >= 0n && binaryCopositive(d, e, f);
  if (b >= 0n || c >= 0n || a <= 0n) return false;
  return binaryCopositive(a * d - b * b, a * e - b * c, a * f - c * c);
}

export function ternaryCopositive(a, b, c, d, e, f) {
  return testPivot(a, b, c, d, e, f) ||
    testPivot(d, b, e, a, c, f) ||
    testPivot(f, c, e, a, b, d);
}

// A pointed cone in a three-dimensional capacity space has a representation
// with at most three rays at any one capacity. This predicate checks exactly
// the one-, two-, and three-coordinate restrictions of the supplied matrix.
export function copositiveOnTriples(matrix) {
  const n = matrix.length;
  for (let i = 0; i < n; i++) {
    if (matrix[i].length !== n || matrix[i][i] < 0n) return false;
    for (let j = 0; j < i; j++) {
      if (matrix[i][j] !== matrix[j][i]) throw Error('asymmetric quadratic form');
      if (!binaryCopositive(matrix[i][i], matrix[i][j], matrix[j][j])) return false;
      for (let k = 0; k < j; k++) {
        if (!ternaryCopositive(matrix[i][i], matrix[i][j], matrix[i][k],
                               matrix[j][j], matrix[j][k], matrix[k][k])) return false;
      }
    }
  }
  return true;
}
