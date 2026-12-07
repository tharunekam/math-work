import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { inflateSync } from 'node:zlib';
import { pathToFileURL } from 'node:url';
import { compactPrimary } from '../all-vector-190/compact-primary.mjs';
// These older source modules also execute independent historical suites when
// imported. Load only their unmodified mathematical declarations. Every byte of
// each extracted declaration must equal its pinned digest before compilation.
const methods = [
  [
    "directPhysical",
    "../verify-local-fourth.mjs",
    1146,
    "6a1ad4f68c760a133f90f9a94dd343c291458f5695da35df04fde9a12d91f0ed"
  ],
  [
    "auditDirect",
    "../verify-local-fourth.mjs",
    822,
    "9fb62f47eb3fc7a91576afa5b27430be73d3ba45dc84dc69d35d9ad5233e754b"
  ],
  [
    "localLineFlags",
    "../verify-local-fourth.mjs",
    1202,
    "24eb750f627f1f763950c16395990620b06a69058ccacaf4e28d9257c07b3bda"
  ],
  [
    "extendPhysical",
    "../verify-primary-physical-third.mjs",
    460,
    "1e926ff8ec2cb9318d621089e115e68e5c243479900b4f76d97ad0952fb9ca57"
  ],
  [
    "solveMarkedIntersection",
    "../../../fragment-intersection/search-fragment-intersections.mjs",
    4740,
    "2daaa5a84b237d2ac8f3fde41925f911eb51f83d3caba5753ba22aa24e9a1fe8"
  ],
  [
    "verifyMarkedLeaf",
    "../../../fragment-intersection/verify-fragment-contradiction.mjs",
    2996,
    "c0a560e0f0331be58ce09278253c3a9da2251c9327ff8dee2bf80a81971d5d2f"
  ]
];
const snippets = methods.map(([name, path, bytes, expected]) => {
  const source = readFileSync(new URL(path, import.meta.url), 'utf8');
  const start = source.indexOf('export function ' + name + '(');
  assert.ok(start >= 0, 'missing ' + name);
  const code = source.slice(start, start + bytes);
  assert.equal(createHash('sha256').update(code).digest('hex'), expected, name);
  return code;
});
const isolatedModule = await import('data:text/javascript;base64,' + Buffer.from(
  "import assert from 'node:assert/strict';\n" + snippets.join('\n')
).toString('base64'));
const {directPhysical, auditDirect, localLineFlags, extendPhysical,
  solveMarkedIntersection, verifyMarkedLeaf} = isolatedModule;

const readLocal = path => JSON.parse(readFileSync(new URL(path, import.meta.url), 'utf8'));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const readArgument = path => JSON.parse(readFileSync(path, 'utf8'));
const digestPhysical = '794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954';
const digestSigned = 'c1e233cdc07e82f256bae02d5ad957a063631b0693a0a33d0cebfc3fa016decb';
function lowMemoryRoot(binaryFile, requested) {
  const binary = readFileSync(binaryFile);
  assert.equal(sha(binary), '1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5');
  assert.equal(binary.length, 59984 * 55);
  const bank = [];
  for (let pos = 0; pos < binary.length; pos += 55) {
    const support = binary[pos], id = binary.readUInt16LE(pos + 1);
    if (!requested.has(support + ":" + id)) continue;
    const cells = Array.from({length: 13}, (_, i) => [
      binary.readUInt16LE(pos + 3 + 4*i), binary.readUInt16LE(pos + 5 + 4*i)]);
    bank.push({support, id, cells});
  }
  assert.equal(bank.length, requested.size);

  const F = 3481, N = 2187, flags = new Uint8Array(F * N);
  for (const start of [0, 1150, 2300, 3450]) {
    const part = readLocal('../../../../bare-physical-flags-' + start + '.json');
    const raw = inflateSync(Buffer.from(part.flags_zlib_base64, 'base64'));
    assert.equal(sha(raw), part.sha256);
    flags.set(raw, start * N);
  }
  const first = readLocal('../../../primary-1660-physical-delta.json');
  assert.equal(sha(flags), first.bare_shard_aggregate_sha256);
  const overlay = readLocal('../../../../../nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json');
  for (const i of overlay.new_exterior_indices) {
    assert.notEqual(flags[i], 1);
    flags[i] = 2;
  }
  function apply(encoded, includesSign) {
    let previous = -1, word = 0, place = 1;
    for (const b of Buffer.from(encoded, 'base64')) {
      word += (b & 127) * place;
      if (b & 128) { place *= 128; continue; }
      previous += 1 + (includesSign ? Math.floor(word / 2) : word);
      assert.equal(flags[previous], 0);
      flags[previous] = includesSign ? 1 + word % 2 : 2;
      word = 0; place = 1;
    }
    assert.equal(place, 1);
  }
  apply(first.delta_base64, true);
  assert.equal(sha(flags), first.flags_sha256);
  apply(readLocal('../primary-1660-physical.json').result.ordered_new_exteriors_base64, false);
  assert.equal(sha(flags), digestPhysical);

  const {catalogue, primary_tables} = readLocal('../../../fixed-host-quotient.json');
  const low = Array.from({length: 81}, () => new Uint8Array(81));
  for (let x = 0; x < 81; x++) for (let y = 0; y < 81; y++) {
    low[x][y] = (x%3 + y%3)%3 + 3 * low[Math.floor(x/3)][Math.floor(y/3)];
  }
  const add = (x,y) => low[x%81][y%81] + 81*low[Math.floor(x/81)][Math.floor(y/81)];
  const opp = Uint16Array.from({length: N}, (_, x) => add(x,x));
  const rep = Uint16Array.from({length: N}, (_, x) => Math.min(x,opp[x]));
  const sub = (x,y) => add(x,opp[y]);
  const D = new Int16Array(N).fill(-1);
  D[1] = D[2] = 0;
  for (const tri of catalogue.specification) {
    const points = tri.map((i,j) => catalogue.rows[i].reduce((value,v) => 3*value+v,0)*3
      + (catalogue.phases[i] + Number(j === 2))%3);
    const t = points.reduce(add,0);
    for (const x of points) for (const y of points) if (x !== y) D[sub(x,y)] = t;
  }
  return {g: {F, N, D, add, sub, opp, rep}, flags, bank, primary: primary_tables[0]};
}

export {sha, readLocal, extendPhysical, solveMarkedIntersection, verifyMarkedLeaf};
export const ops = {direct: directPhysical, audit: auditDirect, local: localLineFlags, digest: sha};
export function prepareRoot(required) {
  const requested = new Set(required.map(([s,i]) => s + ':' + i));
  const data = process.env.W102_NATIVE_59984
    ? lowMemoryRoot(process.env.W102_NATIVE_59984, requested) : compactPrimary(1660);
  assert.equal(sha(data.flags), digestPhysical);
  const snapshot = readLocal('../unique-primary-1660-forbidden-cells-full.json');
  const negative = inflateSync(Buffer.from(snapshot.zlib_base64, 'base64'));
  assert.equal(negative.length, 597872);
  assert.equal(sha(negative), digestSigned);
  return {...data, negative};
}
export function makeEnvironment(g, flags, primary, second, extra, negative) {
  const positives = Array.from({length:g.F}, () => []);
  for (let f=0; f<g.F; f++) for (let x=0; x<g.N; x++) {
    if (flags[f*g.N+x] === 1) positives[f].push(x);
  }
  const known = g.D.slice();
  for (const table of extra) for (const [d,t] of table) {
    assert.ok(known[d] < 0 || known[d] === t);
    known[d] = known[g.opp[d]] = t;
  }
  return {G:g, bare:flags, positives, primary, secondary:second, baseDefects:known,
    p1Outside:new Set(), negative};
}

function main() {
  const mode = process.argv[2];
  assert.ok(mode === 'search' || mode === 'verify', 'Use verify FILE or search LO HI FILE');
  const active = mode === 'verify' ? readArgument(process.argv[3]) : null;
  const [lo, hi] = active ? active.range : process.argv.slice(3, 5).map(Number);
  const ids = readLocal('./domain.json').sorted_original_native_row_ids;
  assert.equal(ids.length, 226);
  assert.ok(Number.isInteger(lo) && Number.isInteger(hi) && 0 <= lo && lo < hi && hi <= ids.length);
  if (active) {
    assert.equal(active.specimen, 323);
    assert.deepEqual(active.condition, [1297, 33]);
    assert.equal(active.primary, 1660);
    assert.equal(active.support, 24);
    assert.equal(active.source_signed_sha256, digestSigned);
    assert.equal(active.primary_physical_sha256, digestPhysical);
    assert.deepEqual(active.records.map(record => record.id), ids.slice(lo, hi));
  }

  const {g,bank,flags,primary,negative} = prepareRoot(ids.slice(lo,hi).map(id => [24,id]));
  const options = new Map(bank.filter(row => row.support === 24).map(row => [row.id,row.cells]));
  const records = [];

  for (let offset = lo; offset < hi; offset++) {
    const id = ids[offset], table = options.get(id);
    assert.ok(table && table.length === 13);
    const state = extendPhysical(g, flags, [primary, table], ops);
    const expected = active?.records[offset - lo];
    if (expected) {
      assert.deepEqual(expected.table, table);
      assert.deepEqual(expected.physical, state.certificate);
    }
    const record = {id, table, physical: state.certificate};
    if (!state.flags) {
      record.status = 'excluded_join';
    } else if (expected?.status === 'unclassified') {
      // The published frontier preserves all cases without a positive contradiction.
      record.status = 'unclassified';
    } else {
      const env = makeEnvironment(g,state.flags,primary,table,[],negative);
      const trace = expected?.trace ?? solveMarkedIntersection(env, 0, 0);
      if (trace.status === 'excluded') {
        record.status = 'excluded_intersection';
        record.trace = trace;
        record.replayed = verifyMarkedLeaf(env, trace);
      } else {
        record.status = 'unclassified';
      }
    }
    if (expected) assert.deepEqual(record, expected);
    records.push(record);
  }
  const excluded = records.filter(record => record.status !== 'unclassified').length;
  if (mode === 'search') {
    const payload = {specimen: 323, condition: [1297, 33], primary: 1660, support: 24,
      range: [lo, hi], eligible_union_size: ids.length, source_signed_sha256: digestSigned,
      primary_physical_sha256: digestPhysical, records};
    writeFileSync(process.argv[5], JSON.stringify(payload) + '\n', {flag: 'wx'});
  }
  console.log(JSON.stringify({mode, range: [lo, hi], checked: records.length, excluded}));
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();
