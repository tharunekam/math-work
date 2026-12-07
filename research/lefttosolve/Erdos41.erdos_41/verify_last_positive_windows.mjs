import assert from 'node:assert/strict';

let windows = 0;
let zeroPresent = 0;
let trueWindows = 0;
let endpointChecks = 0;
for (let mask = 0; mask < (1 << 9); mask++) {
  const member = n => Boolean(mask & (1 << n));
  const C = [0];
  for (let n = 1; n <= 10; n++) C.push(C[n - 1] + (n <= 8 && member(n) ? 1 : 0));
  for (let U = 0; U <= 10; U++) {
    const sites = [];
    for (let x = 1; x <= U; x++) if (x <= 8 && member(x)) sites.push(x);
    sites.push(U + 1);
    const last = sites.map(x => x - 1);
    assert.equal(C[U], sites.length - 1);
    for (let j = 0; j < last.length; j++) {
      assert.equal(C[last[j]], j);
      endpointChecks++;
    }
    for (let N = 0; N <= U; N++) assert.ok(N <= last[C[N]]);
    for (let p = 0; p <= 4; p++) for (let q = 0; q <= 4; q++) {
      for (let L = 0; L <= 10; L++) {
        let direct = false;
        for (let n = L; n <= U; n++) if (p * C[n] ** 3 < q * n) direct = true;
        const endpoint = last.some((x, i) => L <= Math.min(U, x) && p * i ** 3 < q * Math.min(U, x));
        assert.equal(endpoint, direct, JSON.stringify({mask, p, q, L, U}));
        windows++;
        if (member(0)) zeroPresent++;
        if (direct) trueWindows++;
      }
    }
  }
}
process.stdout.write(JSON.stringify({sets: 512, windows, zeroPresent, trueWindows, endpointChecks, pass: true}, null, 2) + '\n');
