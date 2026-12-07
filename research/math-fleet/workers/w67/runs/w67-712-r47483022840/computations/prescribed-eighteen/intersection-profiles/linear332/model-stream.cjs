'use strict';
const fs = require('node:fs');
const path = require('node:path');
const readline = require('node:readline');
const coarse = require('./solver.cjs').buildMarkedLP;
const full = require('../linear331/rooted.cjs').buildMarkedLP;
const read = p => JSON.parse(fs.readFileSync(path.join(__dirname, p), 'utf8'));
const shapes = read('shapes.json');
const bounds = read('../../two-outsider-profiles/bounds.json').P;
const lines = readline.createInterface({ input: process.stdin });
lines.on('line', line => {
  const [i, stage] = JSON.parse(line);
  const { row, shape } = shapes[i];
  const m = (stage === 'coarse' ? coarse : full)(row, shape, bounds);
  if (stage === 'full') {
    m.A.push(m.c.map(v => -v));
    m.b.push(-row[1]);
  }
  const sparse = m.A.map(a => {
    const s = [];
    for (let j = 0; j < a.length; j++) {
      if (a[j]) s.push(j, a[j]);
    }
    return s;
  });
  process.stdout.write(JSON.stringify([m.b, m.upper, sparse]) + '\n');
});
