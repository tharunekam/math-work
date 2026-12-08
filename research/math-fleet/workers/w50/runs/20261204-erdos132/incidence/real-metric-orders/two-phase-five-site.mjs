import assert from 'node:assert/strict';

// A row (x,a,b) denotes (x + i*a*sqrt(23) + i*b*sqrt(3))/32.
const sites = [[0n,0n,0n], [32n,0n,0n], [16n,0n,16n], [-14n,6n,0n], [3n,1n,0n]];
const classes = new Map();
for (let i = 0; i < sites.length; ++i) {
  for (let j = i + 1; j < sites.length; ++j) {
    const [x,a,b] = sites[i].map((v, k) => v - sites[j][k]);
    const pair = [x*x + 23n*a*a + 3n*b*b, 2n*a*b];
    const key = pair.join(',');
    if (!classes.has(key)) classes.set(key, []);
    classes.get(key).push([i,j]);
  }
}
const table = Object.fromEntries(classes);
assert.deepEqual(table, {
  '1024,0': [[0,1],[0,2],[0,3],[1,2]], '32,0': [[0,4]],
  '2944,0': [[1,3]], '864,0': [[1,4],[3,4]], '2496,-192': [[2,3]], '960,-32': [[2,4]]
});
// (-19 + 4s) (-29+s) = 27(17-5s), with s^2=-23.
assert.equal(19n*29n-4n*23n, 27n*17n);
assert.equal(-19n-4n*29n, -27n*5n);
assert.equal(49n+9n*23n, 16n**2n);
assert.equal(19n**2n+16n*23n, 27n**2n);
assert.equal(-7n*27n-38n*8n, -493n);
assert.equal(6n*(-82n*216n+36n*493n), 216n);
console.log(JSON.stringify(table, null, 2));
