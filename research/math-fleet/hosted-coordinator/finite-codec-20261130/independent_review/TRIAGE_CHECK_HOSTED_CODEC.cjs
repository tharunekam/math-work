'use strict';
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const crypto = require('node:crypto');
const base = path.resolve(__dirname, '..');
const read = p => fs.readFileSync(path.resolve(base, p), 'utf8');
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const source = read('../review/fixtures/reference_coordination.py');
if (sha(source) !== 'd21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0') throw Error('Python pin');
const reader = read('inputs/read_receipt.js');
const tests = read('proposed/test_read_receipt.js');
const codec = read('../float-support/coordinator_worker.js');
if (sha(codec) !== '1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358') throw Error('Codec pin');
const context = vm.createContext({});
for (const code of [codec, reader, tests]) vm.runInContext(code, context);
const report = context.runMathFleetReceiptReaderTests(context.MathFleetWorkerCoordinator,
  context.MathFleetReceiptReader, source);
if (report.tests !== 72 || report.passed !== 72 || report.failures.length) throw Error('Reader regression');
const historical = JSON.parse(read('READER_CHECK_RESULT.json')).historical.report;
if (historical.tests !== 68 || JSON.stringify(report.names.slice(0, 68)) !== JSON.stringify(historical.names))
  throw Error('Historical checks lost');
const result = {status: 'PASS_INDEPENDENT_LOCAL_READER_EXECUTION',
  repository: 'tharunekam/math-work', codec_sha256: sha(codec),
  unchanged_reader_sha256: sha(reader), proposed_tests_sha256: sha(tests),
  original_python_sha256: sha(source), tests: report.tests, passed: report.passed,
  historical_68_names_preserved: true, added_cases: report.names.slice(68),
  failures: report.failures, live_hosted_execution: false, remote_writes: 0,
  original_python_reexecuted: false};
fs.writeFileSync(path.join(__dirname, 'TRIAGE_HOSTED_CODEC_CHECK_RESULT.json'),
  JSON.stringify(result, null, 2) + '\n', {flag: 'wx'});
console.log(JSON.stringify({status: result.status, tests: report.tests, failures: report.failures}));
