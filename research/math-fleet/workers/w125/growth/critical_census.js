"use strict";

// Enumerate exactly 1 <= n < 10^H with D(T(n)) <= n by two separate interval constructions.
function criticalCensus(H) {
  if (!Number.isSafeInteger(H) || H < 1 || H > 3000) throw Error("expected 1 to 3000 index digits");
  const power = [1n];
  for (let i = 1; i <= 2 * H; ++i) power.push(power[i-1] * 10n);
  const max = power[H] - 1n;
  const T = n => n * (n+1n) / 2n;
  function sqrt(n) {
    if (n <= 1n) return n;
    let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
    for (;;) {
      const y = (x + n / x) / 2n;
      if (y >= x) {
        if (!(x*x <= n && n < (x+1n)*(x+1n))) throw Error("sqrt bracket");
        return x;
      }
      x = y;
    }
  }
  function lastTriangle(x) {
    if (x < 0n) return -1n;
    const t = (sqrt(8n*x+1n)-1n)/2n;
    if (!(T(t) <= x && x < T(t+1n))) throw Error("triangle inversion");
    return t;
  }
  function differenceA(m) {
    const s = m.toString();
    let out = "";
    for (let i = 1; i < s.length; ++i)
      out += String(Math.abs(s.charCodeAt(i) - s.charCodeAt(i-1)));
    return BigInt(out || "0");
  }
  function differenceB(m) {
    // Work right to left in seven-digit blocks, with exact zero-padding at joins.
    let out = 0n, place = 1n, right = null;
    do {
      const word = Number(m % 10000000n);
      m /= 10000000n;
      let chunk = word;
      const count = m === 0n ? String(word).length : 7;
      for (let i = 0; i < count; ++i) {
        const digit = chunk % 10;
        chunk = Math.floor(chunk / 10);
        if (right !== null) {
          out += BigInt(Math.abs(right-digit))*place;
          place *= 10n;
        }
        right = digit;
      }
    } while (m > 0n);
    return out;
  }
  const byDigits = Array.from({length:H}, () => new Map());
  for (let L = 1; L <= 2*H; ++L) {
    const unit = (power[L]-1n)/9n;
    for (let b = 1n; b <= 9n; ++b) {
      const t = lastTriangle(b*unit);
      for (let n = t-5n; n <= t+5n; ++n) {
        if (n < 1n || n > max) continue;
        const m = T(n), ms = m.toString();
        if (ms.length !== L || ms[0] !== String(b)) continue;
        const v = differenceA(m);
        if (v <= n) byDigits[n.toString().length-1].set(n, v);
      }
    }
  }
  const hits = [], histogram = [];
  let small = 0;
  for (let h = 1; h <= H; ++h) {
    const low = power[h-1], high = power[h]-1n;
    const lowM = T(low), highM = T(high), found = new Set();
    function test(n) {
      const v = differenceB(T(n));
      if (v > n) return;
      if (byDigits[h-1].get(n) !== v || found.has(n)) throw Error("different index, value or multiplicity");
      found.add(n);
      const z = sqrt(8n*v+1n);
      if (z*z === 8n*v+1n) {
        const j=(z-1n)/2n;
        if (T(j) !== v) throw Error("bad output index");
        hits.push([n,T(n),j,v].map(String));
      }
    }
    for (let L = lowM.toString().length; L <= highM.toString().length; ++L) {
      for (let b = 1n; b <= 9n; ++b) {
        const r = Math.max(1, L-h);
        const remaining = L-r;
        const start = b*((power[r]-1n)/9n)*power[remaining];
        const end = start+power[remaining]-1n;
        const left = start < lowM ? lowM : start;
        const right = end > highM ? highM : end;
        if (left > right) continue;
        const first = lastTriangle(left-1n)+1n, last = lastTriangle(right);
        for (let n = first; n <= last; ++n) test(n);
      }
    }
    if (byDigits[h-1].size !== found.size) throw Error("omitted index");
    histogram.push(found.size);
    small += found.size;
  }
  return {index_digits:H, index_range:"1 <= n < 10^"+H, restriction:"D(T(n)) <= n",
          total_slow_outputs:small, slow_counts_by_index_length:histogram,
          columns:["input_index","input_triangle","output_index","digit_difference"],
          all_triangular_hits:hits};
}

if (typeof require !== "undefined" && require.main === module) {
  console.log(JSON.stringify(criticalCensus(Number(process.argv[2])), null, 2));
}
