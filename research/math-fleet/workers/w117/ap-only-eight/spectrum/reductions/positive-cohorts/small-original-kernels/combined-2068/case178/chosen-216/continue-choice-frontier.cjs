'use strict';
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const zlib = require('zlib');
const [engineFile, formulaFile, rootFile, workDir, route, budgetRaw] = process.argv.slice(2);
if (!budgetRaw || !/^\d{2}(x\d{2})*$/.test(route)) {
  throw Error('Use node continue-choice-frontier.cjs ENGINE FORMULA ROOT_JSON WORK_DIR 00x00 WORD_LIMIT');
}
const budget = Number(budgetRaw);
if (!Number.isSafeInteger(budget) || budget <= 0) throw Error('Invalid source word limit');
const hash = b => crypto.createHash('sha256').update(b).digest('hex');
const engine = fs.readFileSync(engineFile);
const git = crypto.createHash('sha1').update('blob ' + engine.length + '\0').update(engine).digest('hex');
if (git !== '1052e765ed7179ac3dc9c6f4cb698b480b29f7d5') throw Error('Unexpected proof engine');
const {originalSearch, auditOriginalTape} = require(path.resolve(engineFile));
const original = fs.readFileSync(formulaFile);
const source = '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729';
if (hash(original) !== source) throw Error('Unexpected source CNF');
const rows = original.toString().trim().split('\n').slice(1).map(line => {
  const terms = line.trim().split(/\s+/).map(Number);
  if (terms.pop() !== 0) throw Error('Original row has no terminator');
  return terms;
});
const indices = route.split('x').map(Number);
let parentFile = rootFile;
let parent = JSON.parse(fs.readFileSync(parentFile));
let guard = parent.guard;
if (parent.source_sha256 !== source || !Array.isArray(guard)) throw Error('Unexpected root');
for (let depth = 0; depth < indices.length; depth++) {
  const suffix = parent.open[indices[depth]];
  if (!Array.isArray(suffix)) throw Error('Route leaves the certified frontier');
  guard = guard.concat(suffix);
  if (depth + 1 < indices.length) {
    parentFile = path.join(workDir, route.split('x').slice(0, depth + 1).join('x') + '.json');
    parent = JSON.parse(fs.readFileSync(parentFile));
    if (JSON.stringify(parent.g) !== JSON.stringify(guard) || parent.original_sha256 !== source) {
      throw Error('Signed ancestor no longer matches its parent');
    }
  }
}
const target = path.join(workDir, route + '.json');
if (fs.existsSync(target)) throw Error('This exact continuation already has a published source file');
const trial = originalSearch(guard, rows, budget);
const audit = auditOriginalTape(trial.raw, guard, rows, 0);
if (trial.model || trial.bounded !== Boolean(audit.frontier.length) || trial.counts.nodes !== audit.counts.nodes) {
  throw Error('Producer / independent preorder replay disagree');
}
const gzip = zlib.gzipSync(trial.raw, {level:3});
const parts = [];
for (let offset = 0; offset < gzip.length; offset += 240000) {
  const piece = gzip.subarray(offset, offset + 240000);
  const part = route + '-' + String(parts.length).padStart(3,'0') + '.gz.b64';
  fs.writeFileSync(path.join(workDir, part), piece.toString('base64') + '\n');
  parts.push([part,piece.length,hash(piece)]);
}
const record = {
  i:indices[indices.length-1], g:guard, counts:audit.counts, open:audit.frontier,
  raw_sha256:hash(trial.raw), gzip_sha256:hash(gzip), parts,
  original_sha256:source, original_prefix:parent.raw_sha256, producer_git:git
};
const temp = target + '.tmp-' + process.pid;
fs.writeFileSync(temp, JSON.stringify(record) + '\n');
fs.renameSync(temp, target);
console.log(JSON.stringify({route, words:audit.counts.nodes, remaining:audit.frontier.length, sha256:record.raw_sha256}));
