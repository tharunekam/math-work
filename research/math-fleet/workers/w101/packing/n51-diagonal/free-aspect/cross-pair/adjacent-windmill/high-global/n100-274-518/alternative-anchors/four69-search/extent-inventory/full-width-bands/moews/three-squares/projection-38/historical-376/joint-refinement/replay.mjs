import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {verify} from './verify.mjs';

const root = process.argv[2] || '.';
const readJson = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
const manifest = readJson('manifest.json');
const certificate = readJson('certificate.json');
function object(sha) {
  const data = execFileSync('git', ['-C', root, 'cat-file', 'blob', sha], {maxBuffer: 8 * 1024 * 1024});
  const digest = createHash('sha1').update('blob ' + data.length).update(Buffer.from([0])).update(data).digest('hex');
  if (digest !== sha) throw Error('Git blob mismatch ' + sha);
  return data.toString('utf8');
}
function labels(hex) {
  const result = [];
  let bits = BigInt('0x' + hex);
  for (let k = 1; bits; k++, bits >>= 1n) if (bits & 1n) result.push(k);
  return result;
}
const codecUrl = 'data:text/javascript;base64,' + Buffer.from(object(manifest.codecBlob)).toString('base64');
const {decodeRules} = await import(codecUrl);
const entries = [];
for (const [, sha] of manifest.originalParts) entries.push(...decodeRules(object(sha)));
for (const [, sha] of manifest.recoveredParts) {
  for (const [parent, children] of JSON.parse(object(sha)).rows) entries.push([parent, children]);
}
const unique = new Set(entries.map(([k, mask]) => k + '/' + mask));
if (unique.size !== manifest.allRules || entries.length !== unique.size) throw Error('rule ledger');
const rules = entries.filter(([k]) => k <= manifest.largestParent).map(([k, mask]) => [k, labels(mask)]);
if (rules.length !== manifest.relevantRules) throw Error('filtered dataset');
const source376 = JSON.parse(object(manifest.ancestorsBlob));
const originalMasks = new Set(source376.fullEligibleArea38.map(row => row[1]));
const source350 = object(manifest.fourBoardSource);
const keyLines = source350.split(String.fromCharCode(10)).filter(line => line.startsWith('private def keys : List ℕ := ['));
const smallMasks = new Set(keyLines.map(line => {
  const keys = JSON.parse(line.slice(line.indexOf('[')));
  return keys.reduce((bits, k) => bits | (1n << BigInt(k - 1)), 0n).toString(16);
}));
for (const [rows, expected] of [[certificate.first, smallMasks], [certificate.second, originalMasks]]) {
  if (expected.size !== rows.length || !rows.every(row => expected.has(row.mask))) throw Error('root census');
}
console.log(JSON.stringify(verify(certificate, rules)));
