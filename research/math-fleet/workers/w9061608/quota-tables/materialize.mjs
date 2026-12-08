import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

function profileAllRows() {
  const width = 21, limit = 2 ** width;
  const frequencies = Array(width + 1).fill(0);
  for (let row = 0; row < limit; row++) {
    let degree = 0;
    for (let vertex = 0; vertex < width; vertex++) degree += (row >>> vertex) & 1;
    const oneRemoved = row & (row - 1);
    const twoRemoved = oneRemoved & (oneRemoved - 1);
    const threeRemoved = twoRemoved & (twoRemoved - 1);
    if ((degree >= 2) !== Boolean(oneRemoved) || (degree >= 3) !== Boolean(twoRemoved) ||
        (degree >= 4) !== Boolean(threeRemoved)) throw Error('degree mismatch for row ' + row);
    frequencies[degree]++;
  }
  return {width, rows: limit, boundaryComparisons: 3 * limit, frequencies};
}

const here = dirname(fileURLToPath(import.meta.url));
const [output] = process.argv.slice(2);
if (!output) throw Error('usage: node materialize.mjs OUTPUT_LEAN');
const digest = source => createHash('sha256').update(source).digest('hex');
let source = readFileSync(join(here, '../rotation-images/TwoRotationCandidate.lean'), 'utf8');
if (digest(source) !== '4612acbe7c1d326e9b83bab71b76cf7418488976f83834c5f4a32ba9c573b71b') {
  throw Error('unexpected two-rotation graph proof');
}
for (const [before, after] of JSON.parse(readFileSync(join(here, 'edits.json')))) {
  if (source.split(before).length !== 2) throw Error('source edit is not unique');
  source = source.replace(before, after);
}
if (digest(source) !== '9fb29049a2032f868a594fdaa9d2b0c0d738a1dcf39dd9fa7b54ec6e45ed9593' || Buffer.byteLength(source) !== 523876) {
  throw Error('unexpected graph source after degree caching');
}
const rows = profileAllRows();
if (JSON.stringify(rows) !== JSON.stringify(JSON.parse(readFileSync(join(here, 'all-rows.json'))))) {
  throw Error('graph degree threshold frequencies differed');
}
writeFileSync(output, source);
console.log(JSON.stringify({sha256: digest(source), bytes: Buffer.byteLength(source), ...rows}));
