'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { execFileSync } = require('node:child_process');

function loadJson(name) {
  return JSON.parse(fs.readFileSync(path.join(__dirname, name), 'utf8'));
}

function run(chart, ...args) {
  return JSON.parse(execFileSync(process.execPath, [path.join(__dirname, chart), ...args.map(String)], {
    cwd: __dirname, env: { ...process.env, OUTDIR: '' }, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024,
  }));
}

function rankCheck(model, orientation, first, end) {
  assert(['ap', 'triangle'].includes(model));
  assert(['horizontal', 'nonvertical'].includes(orientation));
  assert(Number.isInteger(first) && Number.isInteger(end) && first >= 0 && first < end && end <= 27);
  const reference = loadJson(model + '-seed-' + orientation + '.json');
  assert.equal(reference.length, 27);
  let words = 0, largest = 0;
  for (let i = first; i < end; i++) {
    const flags = [];
    if (model === 'triangle') flags.push('--triangle');
    if (orientation === 'horizontal') flags.push('--swap');
    const row = run('four-seed-rows.js', i, ...flags);
    assert.deepEqual(row, reference[i]);
    assert(row.largest < 10 && row.qualifying.length === 0);
    words += row.words;
    largest = Math.max(largest, row.largest);
  }
  return { model, orientation, first, end, words, largest };
}

function genericCheck() {
  const { genericFiveGrade } = require('./generic-five-grade.js');
  const { genericFourChart } = require('./generic-four-chart.js');
  const four = loadJson('cover-4.json').terminal;
  const five = loadJson('cover-5.json').terminal;
  for (const entry of loadJson('four-independent-seeds.json')) {
    const model = four.filter(q => q.d === 1 && q.H.length === 4)[entry.i];
    const charts = Array.from({ length: genericFourChart(model) }, (_, i) => genericFourChart(model, i));
    assert.deepEqual(charts, entry.w);
    assert(charts.every(q => q.maximum < 17));
  }
  for (const entry of loadJson('four-moving-calibrated.json')) {
    const model = four.find(q => q.h === entry.h && JSON.stringify(q.P) === JSON.stringify(entry.P));
    assert.deepEqual(genericFiveGrade(model), entry);
    assert(entry.calibratedMaximum < 17);
  }
  for (const entry of loadJson('five-moving-generic.json')) {
    const { i, ...expected } = entry;
    assert.deepEqual(genericFiveGrade(five[i]), expected);
    assert(expected.maximum < 17);
  }
  return { independentCharts: 54, calibratedFourChordModels: 2, genericFiveChordModels: 6 };
}

if (require.main === module) {
  const [mode, model, orientation, first, end] = process.argv.slice(2);
  const receipt = mode === 'generic' ? genericCheck() : rankCheck(model, orientation, Number(first), Number(end));
  process.stdout.write(JSON.stringify(receipt) + '\n');
}
