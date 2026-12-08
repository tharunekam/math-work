// Exact terminal line count for the mixed character-three case.
// A line contains three coarse cells. Each cell has at most four sites.
const cost = [
  [0, 0, 0, 0, 0],
  [0, 1, 2, 3, 4],
  [0, 2, 3, 3, 5],
  [0, 3, 3, 3, 6],
  [0, 4, 5, 6, 7],
];
const maxShort = [0, 0, 1, 3, 5];
const weight = [0, 1, 1, 6, 10, 2];
const expected = [0, 7, 9, 18, 22, 25];
const expectedTight = [[], [[1,1,1]], [], [[0,3,3]], [[2,3,3]], [[2,3,3]]];
for (let k = 1; k <= 5; k++) {
  const w = weight[k];
  let admitted = 0;
  let smallestSlack = Infinity;
  const tight = [];
  for (let a = 0; a <= 4; a++) {
    for (let b = a; b <= 4; b++) {
      for (let c = b; c <= 4; c++) {
        if (Math.max(cost[a][b], cost[a][c], cost[b][c]) > k) continue;
        if (a === 3 && b === 3 && c === 3) continue;
        if (k === 3 && a > 0 && b === 3 && c === 3) continue;
        const S = a + b + c;
        const E = a*b + b*c + c*a;
        const M = maxShort[a] + maxShort[b] + maxShort[c];
        const slack = (k+w)*S - 2*E - w*M;
        if (slack < 0) throw Error(JSON.stringify({k,a,b,c,slack}));
        if (S && !slack) tight.push([a,b,c]);
        admitted++;
        smallestSlack = Math.min(smallestSlack, slack);
      }
    }
  }
  if (admitted !== expected[k]) throw Error('profile count mismatch');
  if (JSON.stringify(tight) !== JSON.stringify(expectedTight[k])) throw Error('equality cases mismatch');
  console.log({k, admitted, smallestSlack, tight});
}
