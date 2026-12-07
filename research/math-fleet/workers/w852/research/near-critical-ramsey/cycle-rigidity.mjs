// Verify forced triangular minors and integer factorizations for the five-cycle.
const vertices = [0, 1, 2, 3, 4];
const pairs = vertices.flatMap((x, i) => vertices.slice(i + 1).map(y => [x, y]));
const cyclic = (x, y) => Math.abs(x - y) === 1 || Math.abs(x - y) === 4;
const pairIndex = (x, y) => pairs.findIndex(([a,b]) => a === Math.min(x,y) && b === Math.max(x,y));
const permutations = (xs, n) => n === 0 ? [[]] :
  xs.flatMap(x => permutations(xs.filter(y => y !== x), n - 1).map(tail => [x, ...tail]));
const countBits = n => n.toString(2).replaceAll("0", "").length;
const maxErrors = [4, 3, 1];
const counts = [0, 0, 0];
const certificates = [];
for (let n = 1; n <= 3; n++) {
  const table = new Array(1024).fill(0);
  const choices = permutations(vertices, n);
  for (let mask = 0; mask < 1024; mask++) {
    if (countBits(mask) > maxErrors[n-1]) continue;
    let found = false;
    for (const rows of choices) {
      for (const cols of choices) {
        let valid = true;
        for (let i = 0; i < n; i++) {
          for (let j = 0; j <= i; j++) {
            const x = rows[i], y = cols[j];
            if (x === y || (mask & (1 << pairIndex(x,y))) || cyclic(x,y) !== (i === j)) valid = false;
          }
        }
        if (valid) {
          table[mask] = [...rows, ...cols].reduceRight((acc, x) => 5 * acc + x, 0);
          found = true;
          break;
        }
      }
      if (found) break;
    }
    if (!found) throw Error("Missing triangular minor for " + [n, mask]);
    counts[n-1]++;
  }
  certificates.push(table);
}

const upper = [
  {left: vertices.map(() => []), right: []},
  {left: [[1],[1],[0],[0],[0]], right: [[1,1,0,0,0]]},
  {left: [[1,0],[-1,1],[1,0],[0,1],[0,1]], right: [[0,1,0,1,1],[1,0,1,1,1]]},
  {left: [[1,0,0],[0,1,0],[0,0,1],[1,1,0],[0,1,1]],
   right: [[-1,1,0,0,1],[1,-1,1,0,0],[0,1,-1,1,0]]}
];
const expected = [5, 4, 2, 0];
const fits = upper.map(({left, right}, r) => {
  const entries = left.map(row => vertices.map(j => row.reduce((total, x, k) => total + x * right[k][j], 0)));
  const errors = pairs.filter(([x,y]) => entries[x][y] !== Number(cyclic(x,y)) || entries[y][x] !== Number(cyclic(x,y)));
  if (errors.length !== expected[r]) throw Error("Incorrect integer witness");
  return {rankAtMost: r, errors};
});
if (JSON.stringify(counts) !== JSON.stringify([386,176,11])) throw Error("Missing masks");
console.log(JSON.stringify({triangularCertificates: counts, fits}));
