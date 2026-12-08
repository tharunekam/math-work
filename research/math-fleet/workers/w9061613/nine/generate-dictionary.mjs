// node generate-dictionary.mjs SUPPORT_PROFILES_DIRECTORY OUTPUT_DIRECTORY
// Emit the exact ordinary 15-deep frontier labels used by the Lean checker.
import fs from 'node:fs';
import path from 'node:path';
import {
  pathToFileURL
} from 'node:url';
const [helpers, outdir] = process.argv.slice(2);
const {
  strip,
  pairs
} = await import(pathToFileURL(path.resolve(helpers, 'signed-transfer.mjs')));

function buildLabels(d) {
  const z = strip(d),
    labels = new Map();
  const at = (k) => k < 15 ? k : 15 + k % 6;
  for (let p = 0; p < 4; p++) {
    let values = new Set([0]);
    for (let k = 0; k <= 52; k++) {
      const bit = 1n << BigInt(21 * p + at(k));
      for (const x of values) labels.set(x, (labels.get(x) || 0n) | bit);
      let h = 0;
      for (const [i, j] of pairs[p])
        if (i === k && j < d) h |= 1 << j;
      values = z.next(values, h)
    }
  }
  return labels
}
const modulus = 8209,
  pageSize = 256,
  workerNamespace = 'PentominoOrdinaryFrontier';

function dictionaryFiles(labels) {
  const buckets = Array.from({
    length: modulus
  }, () => []);
  for (const [state, hex] of labels) buckets[state % modulus].push([state, hex]);
  for (const rows of buckets) rows.sort((a, b) => a[0] - b[0]);
  const files = [],
    pages = Math.ceil(modulus / pageSize),
    name = i => 'FrontierData' + String(i).padStart(2, '0');
  const row = entries => '[' + entries.map(([s, m]) => '(' + s + ',0x' + m + ')').join(',') + ']';
  for (let i = 0; i < pages; i++) {
    const groups = buckets.slice(i * pageSize, (i + 1) * pageSize);
    const data = 'import LabelledFrontier\n\nnamespace ' + workerNamespace + '\n\nset_option maxRecDepth 50000\n' +
      'set_option maxHeartbeats 0\n\n/-- Finite label dictionary, residue buckets ' + i * pageSize + ' through ' +
      (i * pageSize + groups.length - 1) + '. -/\n' +
      'def data' + i + ' : Array (List Entry) := #[\n  ' + groups.map(row).join(',\n  ') + '\n]\n\nend ' +
      workerNamespace + '\n';
    files.push([name(i) + '.lean', data]);
  }
  const dispatch = Array.from({
    length: pages
  }, (_, i) => '  | ' + i + ' => (data' + i + '[b%256]?).getD []').join('\n');
  const dict = Array.from({
      length: pages
    }, (_, i) => 'import ' + name(i)).join('\n') + '\n\nnamespace ' + workerNamespace +
    '\n\ndef bucket (b : Nat) : List Entry :=\n  match b/256 with\n' + dispatch + '\n  | _ => []\n\nend ' +
    workerNamespace + '\n';
  files.push(['FrontierDictionary.lean', dict]);
  return files;
}
const labels = Array.from(buildLabels(15), ([s, m]) => [s, m.toString(16)]);
const files = dictionaryFiles(labels);
fs.mkdirSync(outdir, {
  recursive: true
});
for (const [name, data] of files) fs.writeFileSync(path.join(outdir, name), data);
console.log(JSON.stringify({
  states: labels.length,
  modulus,
  files: files.length
}));
