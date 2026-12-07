import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {violations} from './literal-chains.mjs';

function signWord(n, sign) {
  let out = '';
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
    for (let c = b + 1; c < n; c++) out += sign(a,b,c) ? '1' : '0';
  }
  return out;
}

function analyze(n, word) {
  let next = 0;
  const signs = Array.from({length:n}, () => Array.from({length:n}, () => []));
  signWord(n, (a,b,c) => { signs[a][b][c] = Number(word[next++]); });
  assert.equal(next, word.length);
  const endpoints = [];
  // A chain is specified by its first point and its last two points.
  for (let a = 0; a < n; a++) {
    const at = Array.from({length:n}, () => []);
    for (let j = a + 1; j < n; j++) {
      let positive = 0, negative = 0;
      for (let i = a; i < j; i++) {
        const mask = i === a ? [4,4] : [0,0];
        for (let h = a; h < i; h++) {
          const s = signs[h][i][j];
          mask[s] |= at[h][i][s] << 1;
        }
        at[i][j] = mask;
        positive |= mask[1];
        negative |= mask[0];
      }
      assert.equal(positive & ~31, 0);
      assert.equal(negative & ~63, 0);
      assert.ok(!(positive & 16) || !(negative & 16));
      assert.ok(!(positive & 8) || !(negative & 32));
      if ((positive & 16) && (negative & 32)) {
        assert.ok(a === 0 || j === n - 1);
        endpoints.push([a,j]);
      }
    }
  }
  return endpoints;
}

const fixedFive = new Set(['013','023','124','134']);
const five = signWord(5, (a,b,c) => fixedFive.has('' + a + b + c));
assert.deepEqual(analyze(5, five), [[0,4]]);

function block(i) {
  if (i < 5) return 0;
  if (i < 9) return 1;
  if (i < 12) return 2;
  return 3;
}
const fifteen = signWord(15, (a,b,c) => {
  const left = block(a);
  if (left === block(c)) return left === 1 || left === 2;
  return left === 0 ? left === block(b) : left !== block(b);
});
assert.deepEqual(analyze(15, fifteen), []);
const direct = violations(15, fifteen);
for (const key of ['positive5','negative6','separate44','separate35']) assert.equal(direct[key], 0);

const capacities = [
  [1,1,1],[2,2,2],[2,3,3],[2,4,4],[2,5,5],
  [3,2,3],[3,3,6],[3,4,10],[3,5,11],
  [4,2,4],[4,3,10],[4,4,14],[4,5,15]
];
const byType = new Map(capacities.map(([p,q,n]) => [p+','+q,n]));
const children = new Map();
let validJoins = 0;
for (const [p,q,n] of capacities) for (const [r,s,m] of capacities) {
  const cases = [
    [p+r, Math.max(2,q,s), true], [Math.max(2,p,r), q+s, true],
    [Math.max(p+1,r), Math.max(q,s+1), p+s <= 5],
    [Math.max(p,r+1), Math.max(q+1,s), r+q <= 5]
  ];
  for (const [x,y,ok] of cases) {
    if (!ok || x > 4 || y > 5) continue;
    const key = x+','+y;
    assert.ok(byType.has(key));
    assert.ok(n+m <= byType.get(key));
    if (n+m === byType.get(key)) children.set(key, [n,m]);
    validJoins++;
  }
}
// Every equality has smaller child capacities and so constructs a finite tree.
for (const [p,q,n] of capacities.slice(1)) {
  const c = children.get(p+','+q);
  assert.ok(c && c[0] < n && c[1] < n);
}

const rows = JSON.parse(readFileSync(new URL('fifteen.json', import.meta.url)));
let witnesses = 0, pairs = 0;
for (const row of rows) {
  if (typeof row[4] !== 'string') continue;
  const matches = analyze(15, row[4]);
  pairs += matches.length;
  witnesses++;
}
assert.equal(witnesses, 873);
assert.equal(pairs, 18);
console.log(JSON.stringify({witnesses,pairs,validJoins,five,fifteen,capacity:15}));
