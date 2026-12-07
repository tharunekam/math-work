const screen = function certifiedTriangleScreen() {
  const S = 10_000_000_000_000,
    scale = BigInt(S);

  function gcd(a, b) {
    while (b) {
      [a, b] = [b, a % b]
    }
    return Math.abs(a)
  }

  function mod(a, n) {
    return (a % n + n) % n
  }

  function mobius(n) {
    let v = 1;
    for (let p = 2; p * p <= n; p++)
      if (n % p === 0) {
        n /= p;
        if (n % p === 0) return 0;
        v = -v
      } return n > 1 ? -v : v
  }

  function phi(n) {
    let m = n,
      r = n;
    for (let p = 2; p * p <= m; p++)
      if (m % p === 0) {
        r -= r / p;
        while (m % p === 0) m /= p
      } if (m > 1) r -= r / m;
    return r
  }

  function atanInverse(k) {
    let lo = 0n,
      hi = 0n,
      den = k,
      sgn = 1;
    for (let l = 0; l < 28; l++) {
      const d = BigInt(2 * l + 1) * den,
        q = scale / d;
      if (sgn > 0) {
        lo += q;
        hi += q + 1n
      } else {
        lo -= q + 1n;
        hi -= q
      }
      den *= k * k;
      sgn = -sgn
    }
    return [lo - 1n, hi + 1n]
  }
  const a5 = atanInverse(5n),
    a239 = atanInverse(239n),
    pil = 16n * a5[0] - 4n * a239[1],
    pih = 16n * a5[1] - 4n * a239[0];
  if (pih - pil >= 650n) throw Error('pi precision');
  const PI = (pil + pih) / 2n;
  const orders = [];
  for (let k = 1; k <= 392; k++)
    if (phi(k) <= 14) orders.push(k);
  const conductors = [...new Set(orders.map(k => 6 * k / gcd(k, 6)))].sort((a, b) => a - b).concat([
    27720
  ]);
  const seen = new Set(),
    winners = [];
  let raw = 0,
    probes = 0,
    negative = 0,
    zero = 0,
    undecided = 0;
  const cof = [1, -1, -1, -1, -1, 1, 1];
  for (const n of conductors) {
    const h = n / 6,
      U = Array.from({
        length: n
      }, (_, i) => i).filter(i => gcd(i, n) === 1);

    function angle(k) {
      const j = Math.min(mod(k, n), n - mod(k, n));
      const low = 4 * j <= n,
        num = low ? 2 * j : n - 2 * j,
        sgn = low ? 1 : -1;
      const x = PI * BigInt(num) / BigInt(n);
      let term = scale,
        v = scale;
      for (let k = 1; k <= 16; k++) {
        term = term * x * x / (scale * scale * BigInt((2 * k) * (2 * k - 1)));
        v += (k % 2 ? -term : term)
      }
      return sgn * Number(v)
    }
    const C = Array.from({
      length: n
    }, (_, i) => angle(i));
    const ram = Array.from({
      length: n
    }, (_, e) => {
      const a = n / gcd(n, e);
      return mobius(a) * phi(n) / phi(a)
    });

    function checkZero(exps) {
      let total = 0;
      for (let i = 0; i < 7; i++)
        for (let j = 0; j < 7; j++) total += cof[i] * cof[j] * ram[mod(exps[i] + exps[j], n)];
      if (total < 0 || !Number.isSafeInteger(total)) throw Error('bad real trace square');
      return total === 0
    }

    function triples(a, b) {
      return [
        [a, h + b, a - b],
        [a - h, b, a - b],
        [a, b, h + a - b]
      ]
    }
    const phaseList = n === 27720 ? [0, h, 2 * h, 3 * h, 4 * h, 5 * h] : Array.from({
      length: n
    }, (_, i) => i);
    for (const a of phaseList)
      for (let b = 0; b < n; b++) {
        raw++;
        const g = gcd(h, gcd(a, b)),
          row = [n / g, a / g, b / g],
          key = row.join(',');
        if (seen.has(key)) continue;
        seen.add(key);
        const ts = triples(a, b);
        let rejected = false;
        for (const k of U) {
          probes++;
          for (let l = 0; l < 3; l++) {
            const [u, v, w] = ts[l], est = S - 2 * C[mod(k * u, n)] - 2 * C[mod(k * v, n)] + 2 * C[
              mod(k * w, n)];
            if (est < -4096) {
              negative++;
              rejected = true;
              break
            }
            if (est <= 4096) {
              if (checkZero([0, u, -u, v, -v, w, -w])) {
                zero++;
                rejected = true;
                break
              } else undecided++
            }
          }
          if (rejected) break
        }
        if (!rejected) winners.push(row)
      }
  }
  const hist = {};
  for (const [n] of winners) hist[n] = (hist[n] || 0) + 1;
  return {
    orders,
    conductors,
    raw,
    unique: seen.size,
    conjugate_probes: probes,
    strict_negative_witnesses: negative,
    exact_zero_witnesses: zero,
    borderline_nonzero_cases: undecided,
    positive: winners.length,
    by_conductor: hist,
    rows: winners
  }
};
console.log(JSON.stringify(screen(), null, 2));
