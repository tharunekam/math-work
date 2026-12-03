// Local, read-only regression checks for the hosted receipt codec replacement.
'use strict';
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const crypto = require('node:crypto');
const root = __dirname;
const read = relative => fs.readFileSync(path.join(root, relative), 'utf8');
const hash = text => crypto.createHash('sha256').update(text).digest('hex');
const coordinator = read('../../open-math-agents/research/math-fleet/tools/coordination.py');
if (hash(coordinator) !== 'd21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0')
  throw Error('Original Python source pin changed');
function run(codecPath, testsPath) {
  const context = vm.createContext({});
  const codec = read(codecPath);
  vm.runInContext(codec, context);
  vm.runInContext(read('inputs/read_receipt.js'), context);
  vm.runInContext(read(testsPath), context);
  return { codec_sha256: hash(codec), report: context.runMathFleetReceiptReaderTests(
    context.MathFleetWorkerCoordinator, context.MathFleetReceiptReader, coordinator) };
}
const old = run('../adapter/coordinator_worker.js', 'inputs/test_read_receipt.js');
const updated = run('../float-support/coordinator_worker.js', 'proposed/test_read_receipt.js');
if (old.codec_sha256 !== '8092f0bc5a5ed29cf083120fa4d876b712c3f1d60ac9facb5a5d7f1b43f9f622' ||
    old.report.tests !== 68 || old.report.failures.length) throw Error('Historical baseline changed');
if (updated.codec_sha256 !== '1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358' ||
    updated.report.tests !== 72 || updated.report.failures.length) throw Error('Updated reader checks failed');
let oldFractionRejection = null;
try { run('../adapter/coordinator_worker.js', 'proposed/test_read_receipt.js'); }
catch (error) { oldFractionRejection = error.message; }
if (!oldFractionRejection || !/integer|fraction|float|number/i.test(oldFractionRejection))
  throw Error('Old codec did not reproduce the fractional-evidence failure');
const result = { status: 'PASS', repository: 'tharunekam/math-work',
  original_coordinator_sha256: hash(coordinator),
  historical: old, replacement: updated, old_codec_fraction_rejection: oldFractionRejection,
  live_hosted_execution: false, remote_writes_performed: 0 };
fs.writeFileSync(path.join(root, 'READER_CHECK_RESULT.json'), JSON.stringify(result, null, 2) + '\n');
console.log(JSON.stringify({ status: result.status, baseline_tests: old.report.tests,
  replacement_tests: updated.report.tests, old_codec_fraction_rejection: oldFractionRejection,
  remote_writes_performed: 0 }));
