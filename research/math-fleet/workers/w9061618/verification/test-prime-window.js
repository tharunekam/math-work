// Check the prime-window list and the exact two quotient factors of the
// collision-volume bound using ordinary integer arithmetic on small inputs.
const limit = 512;
const prime = Array(limit + 1).fill(true);
prime[0] = prime[1] = false;
for (let p = 2; p * p <= limit; p++) {
  if (prime[p]) for (let m = p * p; m <= limit; m += p) prime[m] = false;
}
let windows = 0, collisionCases = 0, nonempty = 0;
for (let top = 0; top <= limit; top++) {
  for (let bits = 0; bits <= 11; bits++) {
    const labels = [];
    for (let p = 2 ** bits; p <= top; p++) if (prime[p]) labels.push(p);
    if (bits * labels.length > 2 * top) throw new Error("prime window");
    windows++;
    if (top > 64) continue;
    for (let A = 0; A <= 14; A++) for (let q = 1; q <= 9; q++) for (let r = 1; r <= 7; r++) {
      const U = Math.floor(A * top / q), V = Math.floor(A / r);
      const count = 2 * U * 2 * V * labels.length;
      const lhs = count * q * r * bits, rhs = 8 * A * A * top * top;
      if (!Number.isSafeInteger(lhs) || !Number.isSafeInteger(rhs) || lhs > rhs) throw new Error("collision volume");
      collisionCases++;
      if (count > 0) nonempty++;
    }
  }
}
console.log(JSON.stringify({windows, collisionCases, nonempty}));
