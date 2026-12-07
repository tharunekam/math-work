'use strict';
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');
const part = process.argv[2] || 'negative-two-first-five.json';
const census = JSON.parse(fs.readFileSync(path.join(__dirname, part), 'utf8'));
for (const expected of census.cases) {
  const actual = spawnSync(process.execPath, [path.join(__dirname,'verify-minimum-deficit.cjs'), ...expected.root.map(String)], {encoding:'utf8'});
  if (actual.status !== 0) throw new Error(actual.stderr);
  const row = JSON.parse(actual.stdout);
  if (JSON.stringify(row) !== JSON.stringify(expected)) throw new Error('Receipt mismatch for '+expected.root.join(','));
  console.log(expected.root.join(',')+' verified');
}
