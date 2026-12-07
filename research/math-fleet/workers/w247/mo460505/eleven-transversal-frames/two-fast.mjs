import fs from 'node:fs';
import assert from 'node:assert/strict';
import {buildKAllowed, c11matrices, fastMatrices} from './orbit-profiles.mjs';
import {placeDirectK} from './coordinates.mjs';
import {placeKFast} from './coordinates-fast.mjs';

const args = process.argv.slice(2);
if (args[0] === 'matrices') {
  const raw = c11matrices(2, 'B', 100000);
  assert.equal(raw.trunc, false);
  assert.equal(raw.out.length, 78060);
  const classes = fastMatrices(raw.out);
  assert.equal(classes.length, 112);
  const models = classes.filter(x => !x.m.some(row => row.every(v => v === 1)));
  assert.equal(models.length, 95);
  console.log(JSON.stringify(models));
} else {
  const [index, start, end, mode = 'cover'] = args;
  const model = JSON.parse(fs.readFileSync(new URL('./two-matrices.json', import.meta.url)))[Number(index)].m;
  const local = buildKAllowed(model, 2);
  const pairs = [];
  for (let a = 0; a < 6; a++) {
    for (let b = 0; b < a; b++) {
      const score = model.reduce((total, row) => total + (row[a] * row[b]) ** 2, 0);
      pairs.push({a, b, score});
    }
  }
  pairs.sort((u, v) => v.score - u.score);
  const {a, b} = pairs[0];
  const T = [0, 1];
  const allowed = local.table[a][b].get(3);
  const place = mode === 'direct' ? placeDirectK : placeKFast;
  for (let label = Number(start); label < Number(end); label++) {
    const x = Math.floor(label / 20), y = label % 20;
    if (!allowed || !(allowed[x] >> y & 1)) continue;
    const result = place(local, T, a, b, label, Infinity);
    assert.equal(result.stopped, false);
    console.log(JSON.stringify({matrix: Number(index), a, b, label, mode, ...result}));
    if (result.hit) break;
  }
}
