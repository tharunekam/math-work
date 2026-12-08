// Run with Node.js: node replay.mjs
// All products, Euclidean divisions, powers, and primality tests use BigInt.
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function prime(n) {
  if (n < 2n) return false;
  for (let p = 2n; p * p <= n; p++) {
    if (n % p === 0n) return false;
  }
  return true;
}

function primeAfter(n) {
  do { n++; } while (!prime(n));
  return n;
}

function primorial(x) {
  let product = 1n;
  for (let p = 2n; p <= x; p++) {
    if (prime(p)) product *= p;
  }
  return product;
}

function verify() {
  let blocks = 0, gapHypothesis = 0, farFromCenter = 0, firstHalfLarge = 0;
  let leftEndpointUnit = 0, extreme = null;
  for (const x of [7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n]) {
    const P = primorial(x);
    for (const d of [2n, 3n, 5n, 6n, 7n, 10n, 15n, 21n, 30n]) {
      if (P % d !== 0n) continue;
      const c = P / d;
      if (P / gcd(P, c) !== d) throw Error("center denominator");
      for (const y of [3n*x, 5n*x, 8n*x, 13n*x]) {
        const radius = y / d;
        for (let t = x; t*t <= radius**3n; t++) {
          const q = primeAfter(t);
          for (let r = 0n; r < d; r++) {
            blocks++;
            const b = c + d*t + r;
            if ((b-c)/d !== t) throw Error("scaled displacement");
            if ((q-t)**3n > t*t) continue;
            gapHypothesis++;
            const site = c + d*q, m = site - b;
            if (!(1n <= m && m <= y && gcd(site, P) === 1n)) {
              throw Error("progression survivor");
            }
            if (b-c <= 2n*y) continue;
            farFromCenter++;
            if (2n*b+y >= P || b**10n <= y**19n) continue;
            firstHalfLarge++;
            if (gcd(b,P) !== 1n) continue;
            leftEndpointUnit++;
            if (!extreme || (b-c)*extreme.y > (extreme.b-extreme.c)*y) {
              extreme = { x, P, d, c, y, t, r, b, q, m };
            }
          }
        }
      }
    }
  }
  return { blocks, gapHypothesis, farFromCenter, firstHalfLarge, leftEndpointUnit, extreme };
}


// Exercise the additional multiplier contributed by a carry into the last
// index and check the exact shift-by-one formula on the reflected block.
function verifyExact() {
  let eligible = 0, primeGap = 0, carryOnly = 0, reflected = 0, reflectedCarryOnly = 0;
  let carryExample = null;
  for (const x of [7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n]) {
    const P = primorial(x);
    for (const d of [2n, 3n, 5n, 6n, 7n, 10n, 15n, 21n, 30n]) {
      if (P % d !== 0n) continue;
      const c = P / d;
      for (const y of [3n*x, 5n*x, 8n*x, 13n*x]) {
        const short = y / d;
        for (let t = x; t*t <= (short+1n)**3n; t++) {
          const q = primeAfter(t);
          for (let r = 0n; r < d; r++) {
            const b = c + d*t + r, u = (b+y-c) / d;
            if (t*t > (u-t)**3n) continue;
            eligible++;
            if ((q-t)**3n > t*t) continue;
            primeGap++;
            const site = c+d*q, m = site-b, extra = t*t > short**3n;
            if (!(t < q && q <= u && 1n <= m && m <= y && gcd(site, P) === 1n)) {
              throw Error("exact right strip");
            }
            if (extra) carryOnly++;
            if (b+y >= P) continue;
            const left = P-b-y-1n, center = P-c, offset = y+1n-m;
            const low = (center-left-y-1n)/d, high = (center-left-1n)/d;
            if (!(P/gcd(P,center) === d && center > left+y && t === low && u === high &&
                1n <= offset && offset <= y && left+offset === P-site && gcd(left+offset,P) === 1n)) {
              throw Error("exact reflected strip");
            }
            reflected++;
            if (extra) {
              reflectedCarryOnly++;
              if (!carryExample) carryExample = { x, d, y, t, r, u, q, m, left, center, offset };
            }
          }
        }
      }
    }
  }
  return { eligible, primeGap, carryOnly, reflected, reflectedCarryOnly, carryExample };
}

console.log(JSON.stringify({ conservative: verify(), exact: verifyExact() },
  (_, n) => typeof n === "bigint" ? n.toString() : n, 2));
