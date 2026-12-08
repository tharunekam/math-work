'use strict';
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const {combine} = require('./distinct-mixed-common-traces.js');
const [root, out, frozen] = process.argv.slice(2);
const folders = [
  'five-circular-eight-three-one-fixed',
  'five-circular-eight-three-one-fixed/reverse',
  'five-circular-eight-three-two-fixed/distinct',
  'five-circular-eight-three-two-fixed/distinct/reverse'
];
const expected = frozen ? JSON.parse(fs.readFileSync(frozen)).sourceBlobs : null;
const files = expected ? Object.keys(expected) : folders.flatMap(d =>
  fs.readdirSync(path.join(root, d)).filter(f => /^rows-\d+\.json$/.test(f)).sort().map(f => path.join(d, f))
);
const tables = [[new Map(), new Map()], [new Map(), new Map()]];
const sourceBlobs = {};
for (const f of files) {
  const bytes = fs.readFileSync(path.join(root, f));
  const digest = crypto.createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex');
  if (expected && expected[f] !== digest) throw Error('Projection source mismatch at ' + f);
  sourceBlobs[f] = digest;
  const table = tables[f.startsWith(folders[2]) ? 1 : 0][f.includes('/reverse/') ? 1 : 0];
  for (const row of JSON.parse(bytes)) if (!row.wild) {
    if (table.has(row.id)) throw Error('Duplicate projection ID');
    table.set(row.id, new Set(row.polys.map(p => p.join())));
  }
}
const result = combine(tables);
if (result.missing) throw Error('Uncontrolled trace direction for ' + result.missing + ' words');
result.sourceBlobs = sourceBlobs;
fs.writeFileSync(out, JSON.stringify(result));
console.log(result.words.length, result.polys.length, result.allPairs, result.strong.length, result.maxWords);
