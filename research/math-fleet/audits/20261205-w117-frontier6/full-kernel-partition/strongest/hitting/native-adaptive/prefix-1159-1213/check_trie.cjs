'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const p = JSON.parse(fs.readFileSync(path.join(__dirname, 'composition.json')));
const bytes = fs.readFileSync(process.argv[2]);
if (crypto.createHash('sha256').update(bytes).digest('hex') !== p.roster_sha256) throw Error('canonical roster hash');
const roster = JSON.parse(bytes);
const actual = roster.flatMap((g, i) => p.prefix.every((x,j) => g[j] === x) ? [i] : []);
if (actual.length !== 55 || actual.some((x,i) => x !== 1159+i) || JSON.stringify(actual) !== JSON.stringify(p.canonical_descendants)) throw Error('canonical range');
for (let assignment = 0; assignment < 8; assignment++) {
  const guard = new Set(p.prefix.concat(p.split_variables.map((x,i) => assignment & (1 << i) ? x : -x)));
  if (!Object.values(p.source_inputs).some(q => q.guard.every(x => guard.has(x)))) throw Error('uncovered assignment');
}
console.log('Three Boolean splits cover all eight assignments and the complete 55-terminal subtree.');
