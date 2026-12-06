import {readFile} from 'node:fs/promises';
import {symbolicStrip} from './binary-strip.mjs';

const expected = JSON.parse(await readFile(new URL('binary-strip-audit.json', import.meta.url), 'utf8'));
let comparisons = 0;
let examined = 0;
function direct(width, rows, center) {
  const results = new Set();
  for (const row of rows) {
    for (const exterior of [0, 1]) {
      const bits = Array.from({length: width}, (_, i) => (row >>> i) & 1);
      let result = 0;
      for (let i = 0; i < width; i++) {
        const left = i === 0 ? center : bits[i - 1];
        const right = i + 1 === width ? exterior : bits[i + 1];
        result += (left ^ (bits[i] | right)) * 2 ** i;
      }
      results.add(result);
      examined++;
    }
  }
  return Array.from(results).sort((a, b) => a - b);
}

for (const width of expected.every_subset_widths) {
  const diagram = symbolicStrip(width);
  const size = 2 ** width;
  for (let mask = 0; mask < 2 ** size; mask++) {
    const rows = [];
    for (let i = 0; i < size; i++) if (mask & (1 << i)) rows.push(i);
    const root = diagram.fromRows(rows);
    for (const center of [0, 1]) {
      const wanted = direct(width, rows, center);
      const actual = diagram.values(diagram.step(root, center)).sort((a, b) => a - b);
      if (wanted.length !== actual.length || wanted.some((x, i) => actual[i] !== x)) {
        throw Error('Incorrect image at width ' + width + ', row-subset mask ' + mask);
      }
      comparisons++;
    }
  }
}
if (comparisons !== expected.comparisons || examined !== expected.computed_successors) {
  throw Error('Incomplete finite image audit');
}

for (const record of expected.stationary_black) {
  const diagram = symbolicStrip(record.width);
  let root = diagram.all;
  for (let t = 0; t < record.first_stable; t++) {
    const next = diagram.step(root, 1);
    if (next === root) throw Error('Premature saturation');
    root = next;
  }
  if (diagram.step(root, 1) !== root || String(diagram.count(root)) !== record.rows ||
      diagram.nodes() !== record.nodes || diagram.frontiers() !== record.frontier_states) {
    throw Error('Incorrect stationary image at width ' + record.width);
  }
}
console.log(JSON.stringify({comparisons, examined, stationary: expected.stationary_black}));
