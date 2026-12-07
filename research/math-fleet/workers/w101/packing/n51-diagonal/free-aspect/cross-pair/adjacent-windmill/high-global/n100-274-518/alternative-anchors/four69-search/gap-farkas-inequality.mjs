export const createGapFarkasCut = (count, certifyInteger) => (rows, bounds, dual, positive) => {
  const certificate = certifyInteger(rows, bounds, dual, Array.from({ length: count }, (_, index) => index));
  if (!certificate) return null;
  const coefficients = positive.map((_, index) => {
    const offset = count + 4 * index;
    return certificate.weights[offset] + certificate.weights[offset + 1] -
      2 * certificate.weights[offset + 2] + 2 * certificate.weights[offset + 3];
  });
  let constant = -certificate.bound;
  for (let index = 0; index < positive.length; index++) constant -= coefficients[index] * positive[index][1];
  function gcd(a, b) {
    a = Math.abs(a);
    b = Math.abs(b);
    while (b) { const next = a % b; a = b; b = next; }
    return a;
  }
  let divisor = Math.abs(constant);
  for (const coefficient of coefficients) divisor = gcd(divisor, coefficient);
  if (!divisor) throw new Error("empty separating inequality");
  return { constant: constant / divisor,
    coefficients: coefficients.map(value => value / divisor),
    kind: "integer_farkas", certificate, divisor };
};
