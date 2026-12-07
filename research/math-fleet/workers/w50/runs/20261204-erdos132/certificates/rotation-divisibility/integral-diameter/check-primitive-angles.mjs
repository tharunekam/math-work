const audit = function primitiveAngles() {
  function gcd(a, b) {
    while (b) {
      [a, b] = [b, a % b]
    }
    return a
  }

  function mobius(n) {
    let s = 1;
    for (let p = 2; p * p <= n; p++)
      if (n % p === 0) {
        n /= p;
        s = -s;
        if (n % p === 0) return 0
      } if (n > 1) s = -s;
    return s
  }
  const acceptable = [];
  let tested = 0,
    primitive = 0,
    fail = 0;
  for (let k = 1; k <= 2048; k++) {
    let phi = 0,
      valid = true;
    for (let j = 0; j < k; j++)
      if (gcd(j, k) === 1) {
        phi++;
        primitive++;
        if (6 * Math.min(j, k - j) > k) valid = false
      } if (valid) {
      if (2 * mobius(k) < phi) throw Error('trace');
      acceptable.push(k)
    } else fail++;
    tested++
  }
  if (acceptable.join(',') !== '1,6') throw Error('angular classification');
  return {
    orders: tested,
    primitive_conjugates: primitive,
    rejected_orders: fail,
    accepted_orders: acceptable
  }
};
console.log(JSON.stringify(audit(), null, 2));
