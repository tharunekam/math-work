'use strict';
const fs = require('node:fs'), path = require('node:path');
const root = __dirname;
function read(key) {
  const direct = path.join(root, key);
  return fs.readFileSync(fs.existsSync(direct) ? direct : path.join(root, 'implementation', key), 'utf8');
}
const scope = JSON.parse(read('scope.json'));
const full = !process.argv.includes('--cached-inputs');
const engine = require('./implementation/solver');
let words;
if (scope.mode === 'original') words = engine.fileGraph(read, scope.L, full, !process.argv.includes('--cached-graph'));
else if (scope.mode === 'restricted') words = require('./implementation/restricted').verify(read, scope.L, full).words;
else throw Error('unknown graph mode');
if (words.length !== scope.words) throw Error('original graph cardinality');
let first = 0, second = 0;
for (let offset = 0; offset < words.length; offset += 2000) {
  const expected = JSON.parse(read('shards/part-' + offset + '/receipt.json'));
  const part = words.slice(offset, offset + 2000);
  const got = engine.solveWords(read, scope.L, part, expected);
  if (got.original !== part.length || got.verified !== part.length || got.remaining.length !== 0) {
    throw Error('open order-' + got.n + ' energy-' + got.L + ' shard at ' + offset);
  }
  first += got.stage1Passed; second += got.stage2Passed;
}
if (first + second !== words.length) throw Error('coverage mismatch');
console.log(JSON.stringify({ n: 49, L: scope.L, words: words.length, firstStage: first, secondStage: second, remaining: 0, fullInputs: full }));
