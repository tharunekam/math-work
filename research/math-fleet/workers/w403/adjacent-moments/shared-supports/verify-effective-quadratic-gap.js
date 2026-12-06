function integerSqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}

function restoringSqrtTwo(bits) {
  let root = 1n, remainder = 1n;
  for (let i = 0; i < bits; i++) {
    root *= 2n;
    remainder *= 4n;
    const increment = 2n * root + 1n;
    if (remainder >= increment) {
      remainder -= increment;
      root++;
    }
  }
  return root;
}

function checkLowBlock(h, mode) {
  const jStop = 483 + 18 * h;
  const precision = Math.floor(jStop / 2) + h + 2;
  const radicand = 1n << BigInt(2 * precision + 1);
  const root = mode === 'newton' ? integerSqrt(radicand) : restoringSqrtTwo(precision);
  if (!(root * root <= radicand && (root + 1n) ** 2n > radicand)) throw Error('inexact root');
  const dyadic = 1n << BigInt(h), scale = dyadic ** 2n;
  const counts = { odd_exponents: 0, odd_orders: 0, excluded_rows: 0, survivors: [] };
  for (let j = 2003; j < jStop; j += 2) {
    counts.odd_exponents++;
    const m = (j - 1) / 2;
    const p = (root >> BigInt(precision - m)) - 1n;
    if (p % 2n === 0n) continue;
    counts.odd_orders++;
    const centre = (2n * p + 3n) * dyadic;
    const low = centre - dyadic / 2n, high = centre + dyadic / 2n;
    const clamp = x => x < low ? low : (x > high ? high : x);
    const exp = j + 2*h + 2, q = 1n << BigInt(exp);
    let survivor;
    if (mode === 'newton') {
      const below = root >> BigInt(precision - m - h - 1);
      const candidates = new Set([clamp(below), clamp(below + 1n)]);
      for (const x of candidates) {
        const d = x*x - q;
        if (-8n*scale < d && d < 31n*scale) survivor = true;
      }
    } else {
      // Determine the full integer interval for q−8·4^h < X² < q+31·4^h.
      // Values outside [low,high] cannot come from an admissible signed prefix.
      const base = root >> BigInt(precision - m - h - 1);
      if (low*low >= q + 31n*scale || high*high <= q - 8n*scale) {
        survivor = false;
      } else {
        // Locate the first admissible square above the strict lower endpoint.
        let left = low > base - 64n ? low : base - 64n;
        let right = high < base + 64n ? high : base + 64n;
        if (left > low && left*left > q - 8n*scale) throw Error('lower search bound');
        if (right < high && right*right < q + 31n*scale) throw Error('upper search bound');
        if (left <= right) {
          while (left < right) {
            const mid = (left + right) >> 1n;
            if (mid*mid > q - 8n*scale) right = mid;
            else left = mid+1n;
          }
          survivor = q-8n*scale < left*left && left*left < q+31n*scale;
        }
      }
    }
    if (survivor) counts.survivors.push(j);
    else counts.excluded_rows++;
  }
  return { prefix_limit: h, first_j: 2003, j_upper_exclusive: jStop, ...counts };
}
function verify() {
  const outputs = [1003,1004].map(h => {
    const a = checkLowBlock(h,'newton'), b = checkLowBlock(h,'restoring');
    if (JSON.stringify(a) !== JSON.stringify(b)) throw Error('independent algorithms disagree');
    return a;
  });
  if (outputs[0].survivors.length || !outputs[1].survivors.includes(2013)) throw Error('unexpected grid');
  return { algorithms: ['Newton square root and nearest admissible integers', 'restoring square root and signed search interval'],
    norm_bounds: { strict_lower: -8, strict_upper: 31 }, grids: outputs };
}
if (typeof module !== 'undefined' && require.main === module) {
  process.stdout.write(JSON.stringify(verify(), null, 2) + '\n');
}
