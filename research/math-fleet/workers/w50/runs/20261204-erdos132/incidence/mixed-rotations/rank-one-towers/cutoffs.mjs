function certifyDyadicCutoff(orders) {
  const scale = 10n ** 110n;

  function isqrt(n) {
    let x = n,
      y = (x + 1n) / 2n;
    while (y < x) {
      x = y;
      y = (x + n / x) / 2n
    }
    return x
  }

  function at(k) {
    let lo = 0n,
      hi = 0n,
      p = k;
    for (let j = 0; j < 200; j++) {
      const q = scale / (p * BigInt(2 * j + 1));
      if (j % 2) {
        lo -= q + 1n;
        hi -= q
      } else {
        lo += q;
        hi += q + 1n
      }
      p *= k * k
    }
    return [lo - 1n, hi + 1n]
  }
  const x = at(5n),
    y = at(239n),
    piLo = 16n * x[0] - 4n * y[1],
    piHi = 16n * x[1] - 4n * y[0];
  const root = isqrt(15n * scale * scale);
  let sLo = 0n,
    sHi = 0n,
    p = 1n;
  for (let j = 0; j < 160; j++) {
    const q = scale / (p * BigInt(2 * j + 1));
    if (j % 2) {
      sLo -= q + 1n;
      sHi -= q
    } else {
      sLo += q;
      sHi += q + 1n
    }
    p *= 15n
  }
  const atanLo = (sLo - 1n) * scale / (root + 1n),
    atanHi = (sHi + 1n) * scale / root + 1n;
  const lower = scale / 2n - atanHi * scale / piLo - 1n,
    upper = scale / 2n - atanLo * scale / piHi + 1n;
  let xcf = lower,
    ycf = scale,
    pp = 0n,
    qq = 1n,
    P = 1n,
    Q = 0n;
  while (Q < 10n ** 23n) {
    const a = xcf / ycf;
    [xcf, ycf] = [ycf, xcf % ycf];
    [pp, P] = [P, a * P + pp];
    [qq, Q] = [Q, a * Q + qq]
  }
  const abs = v => v < 0n ? -v : v,
    err = [abs(P * scale - Q * lower), abs(P * scale - Q * upper)].reduce((a, b) => a > b ? a : b);
  if (2n * 10n ** 20n * err >= scale) throw Error('approximation insufficient');
  if (abs(P * qq - pp * Q) !== 1n) throw Error('not reduced');
  const models = [];
  for (const [m, e] of orders) {
    let cutoff = 0;
    while (2n ** BigInt(cutoff) <= 2n * Q * BigInt(e * m)) cutoff++;
    const directMax = 2 * e * cutoff,
      feasible = [];
    for (let t = 1; t <= directMax; t++) {
      const k = BigInt(m * t),
        L = k * lower,
        H = k * upper,
        q = (L + H + scale) / (2n * scale);
      const dl = L - q * scale,
        dh = H - q * scale;
      const dist = dl <= 0n && dh >= 0n ? 0n : (abs(dl) < abs(dh) ? abs(dl) : abs(dh));
      if (dist ** BigInt(2 * e) * 2n ** BigInt(t) <= (scale * BigInt(e * m)) ** BigInt(2 * e)) feasible.push(t);
    }
    models.push({
      m,
      e,
      directMax,
      feasible
    });
  }
  return {
    precision: scale.toString(),
    omega_lower: lower.toString(),
    omega_upper: upper.toString(),
    p: P.toString(),
    q: Q.toString(),
    scaled_error: err.toString(),
    models
  };
}


console.log(JSON.stringify(certifyDyadicCutoff([[180,2],[270,1],[300,2],[450,1],[540,2],[750,1]]), null, 2));
