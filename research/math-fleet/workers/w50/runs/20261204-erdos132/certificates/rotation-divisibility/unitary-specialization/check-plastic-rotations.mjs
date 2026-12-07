// Evaluate rational unit phases at odd powers. All polynomial values use integer numerators and explicit powers of the common denominator.
const audit = function audit() {
  const gcd = (x, y) => {
    while (y) {
      [x, y] = [y, x % y]
    }
    return Math.abs(x)
  };
  const add = ([x, y], [a, b]) => [x + a, y + b],
    neg = ([x, y]) => [-x, -y],
    mul = ([x, y], [a, b]) => [x * a - y * b, x * b + y * a],
    conjugate = ([x, y]) => [x, -y],
    equal = ([x, y], [a, b]) => x === a && y === b;
  let phases = 0,
    unit = 0,
    norm_not_one = 0;
  let degrees = [1, 3, 5, 7, 9, 11, 13],
    checks = 0;
  const one = [1n, 0n];

  function pow(z, k) {
    let x = one;
    while (k--) x = mul(x, z);
    return x
  }
  for (let v = 1; v <= 13; v++)
    for (let u = -13; u <= 13; u++) {
      if (gcd(Math.abs(u), v) !== 1) continue;
      phases++;
      let a = BigInt(u),
        b = BigInt(v),
        denominator = a * a + b * b,
        numerator = [b * b - a * a, 2n * a * b];
      for (let k of degrees) {
        let T = pow(numerator, k),
          D = denominator ** BigInt(k),
          D3 = D ** 3n,
          T2 = mul(T, T),
          T3 = mul(T, T2),
          P = add(add(T3, neg(mul(T, [D * D, 0n]))), [-D3, 0n]),
          Q = add(add([D3, 0n], neg(mul(T2, [D, 0n]))), neg(T3));
        if (equal(P, [0n, 0n]) || equal(Q, [0n, 0n])) throw Error('zero/pole');
        if (!equal(add(neg(mul(T, P)), mul(add([D, 0n], neg(T)), Q)), [D ** 4n, 0n])) throw Error(
          'bezout');
        if (!equal(mul(T3, conjugate(P)), mul(Q, [D3, 0n]))) throw Error('reciprocal');
        const pnorm = mul(P, conjugate(P));
        if (!equal(pnorm, mul(Q, conjugate(Q)))) throw Error('unitary');
        if (!equal(pnorm, [D ** 6n, 0n])) norm_not_one++;
        unit++;
        checks += 3
      }
    }
  return {
    rational_unit_circle_parameters: phases,
    odd_powers: degrees,
    nonlinear_phases: unit,
    exact_bezout_reciprocal_modulus_checks: checks,
    nonunit_modulus_P: norm_not_one
  }
};
console.log(JSON.stringify(audit(), null, 2));
