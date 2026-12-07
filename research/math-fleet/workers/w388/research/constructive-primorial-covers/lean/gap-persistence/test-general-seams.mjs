// Run with node test-general-seams.mjs
function gcd(a, b) {
  while (b > 0) [a, b] = [b, a % b];
  return a;
}
const primes = [];
for (let q = 3; q <= 127; q++) {
  let prime = true;
  for (let d = 2; d * d <= q; d++) if (q % d === 0) prime = false;
  if (prime) primes.push(q);
}
let wheels = 0, seams = 0, exceptional = 0, ordinary = 0;
const widths = {};
for (let m = 3; m <= 150; m++) {
  let s = 2;
  while (gcd(m, s) !== 1) s++;
  for (const q of primes) {
    if (m % q === 0) continue;
    wheels++;
    let count = 0;
    for (let t = 1; t < q; t++) {
      const k = t * m;
      let left = k - 1, right = k + 1;
      while (gcd(m * q, left) !== 1) left--;
      while (gcd(m * q, right) !== 1) right++;
      const L = (k - 1) % q === 0 ? k - s : k - 1;
      const R = (k + 1) % q === 0 ? k + s : k + 1;
      if (left !== L || right !== R || left < 1 || right >= m * q)
        throw new Error(JSON.stringify({m, q, t, left, right, L, R}));
      const width = right - left;
      widths[width] = (widths[width] || 0) + 1;
      seams++;
      if (width === 2) ordinary++;
      else { count++; exceptional++; }
    }
    if (count !== 2) throw new Error(JSON.stringify({m, q, count}));
  }
}
console.log(JSON.stringify({wheels, seams, exceptional, ordinary, widths}, null, 2));
