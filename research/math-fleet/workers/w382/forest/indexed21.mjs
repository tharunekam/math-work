import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {createReadStream, mkdirSync, readFileSync, statSync, writeFileSync} from 'node:fs';
import {basename, join} from 'node:path';
import {createInterface} from 'node:readline';
import {createGunzip, gzipSync, gunzipSync} from 'node:zlib';
import {fileURLToPath} from 'node:url';

function makeGeometry() {
  const rows = [];
  for (const [length, capacity] of [[4,3], [12,8], [18,11], [24,14]]) {
    for (let step = 1; (length - 1) * step < 90; step++) {
      for (let first = 0; first + (length - 1) * step < 90; first++) {
        const sites = Array.from({length}, (_, i) => first + i * step);
        if (sites.at(-1) >= 45) rows.push({sites, capacity});
      }
    }
  }
  return rows;
}

function requireValid(condition, message) {
  if (!condition) throw Error(message);
}

function count32(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (Math.imul((x + (x >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24);
}

function sliceBits(weights) {
  const planes = [];
  for (let i = 0; i < 45; i++) {
    let weight = weights[i];
    for (let b = 0; weight; b++, weight = Math.floor(weight / 2)) {
      if (!planes[b]) planes[b] = [0, 0];
      if (weight % 2) planes[b][i < 32 ? 0 : 1] |= 1 << (i % 32);
    }
  }
  return planes;
}

function dot(planes, low, high) {
  let value = 0;
  for (let b = 0; b < planes.length; b++) {
    const [a, c] = planes[b];
    value += 2 ** b * (count32(low & a) + count32(high & c));
  }
  return value;
}

function validateWord(mask, population) {
  requireValid(Number.isSafeInteger(mask) && mask >= 0 && mask < 2**45, 'invalid physical word');
  requireValid(count32(mask | 0) + count32(Math.floor(mask / 2**32)) === population, 'different population');
  const w = BigInt(mask);
  for (let d = 1n; 3n*d < 45n; d++) {
    requireValid((w & (w >> d) & (w >> (2n*d)) & (w >> (3n*d))) === 0n, 'left word contains a progression');
  }
}

function normalizeDual(raw, size) {
  const [tag, d, terms] = raw;
  requireValid(raw.length === 3 && (tag === 'l' || tag === 'r') &&
    Number.isSafeInteger(d) && d >= 0 && d < 2**32, 'invalid dual');
  const weights = new Map();
  for (const term of terms) {
    const pair = tag === 'l' ? [term, 1] : term;
    requireValid(Array.isArray(pair) && pair.length === 2, 'invalid weighted term');
    const [row, weight] = pair;
    requireValid(Number.isInteger(row) && 0 <= row && row < size &&
      Number.isSafeInteger(weight) && weight > 0, 'invalid geometric row');
    weights.set(row, (weights.get(row) || 0) + weight);
  }
  const ordered = [...weights].sort((a,b) => a[0]-b[0]);
  return [d, ordered.every(([, w]) => w === 1) ? ordered.map(([id]) => id) : ordered];
}

function evaluator(dual, rows, population) {
  const [d, terms] = dual, coefficients = Array(90).fill(0);
  requireValid(Number.isInteger(d) && d >= 0 && d < 2**32, 'invalid stored denominator');
  let cost = 0, mass = 0, previous = -1;
  for (const entry of terms) {
    const [index, weight] = typeof entry === 'number' ? [entry, 1] : entry;
    requireValid(Number.isInteger(index) && previous < index && index < rows.length &&
      Number.isSafeInteger(weight) && weight > 0, 'invalid stored row weight or order');
    previous = index;
    mass += weight;
    requireValid(Number.isSafeInteger(mass) && mass < 2**32, 'weight exceeds exact arithmetic range');
    const {sites, capacity} = rows[index];
    cost += capacity * weight;
    for (const site of sites) coefficients[site] += weight;
  }
  const right = coefficients.slice(45);
  const subtract = right.map(value => Math.max(0, d - value));
  return {
    threshold: cost + subtract.reduce((a,b) => a+b, 0) - d * (41 - population),
    selectedLeft: sliceBits(coefficients.slice(0,45)),
    fixedTrue: sliceBits(right.map(value => Math.max(0, value - d))),
    fixedFalse: sliceBits(subtract),
  };
}

function indexTrees(records, population) {
  const rows = makeGeometry(), nodes = [], duals = [], roots = [];
  const dualIndex = new Map(), nodeIndex = new Map();
  function add(node, key) {
    if (nodeIndex.has(key)) return nodeIndex.get(key);
    const id = nodes.length;
    nodes.push(node);
    nodeIndex.set(key, id);
    return id;
  }
  function visit(tree) {
    if (tree[0] === 's') {
      const site = tree[1];
      requireValid(tree.length === 4 && Number.isInteger(site) && site >= 0 && site < 45, 'invalid physical split');
      const node = [site, visit(tree[2]), visit(tree[3])];
      return add(node, node.join(','));
    }
    const dual = normalizeDual(tree, rows.length), key = JSON.stringify(dual);
    let id = dualIndex.get(key);
    if (id === undefined) {
      id = duals.length;
      duals.push(dual);
      dualIndex.set(key, id);
    }
    return add([id], String(id));
  }
  let previous = -1;
  for (const [word, tree] of records) {
    requireValid(word > previous, 'physical roots out of order');
    previous = word;
    roots.push([word, visit(tree)]);
  }
  return {population, duals, nodes, roots};
}

function replayIndex(block) {
  const {population, duals, nodes, roots} = block, rows = makeGeometry();
  requireValid(population === 21 || population === 22, 'unsupported population');
  requireValid(roots.length > 0, 'empty block');
  const scores = duals.map(d => evaluator(d, rows, population));
  const reached = new Set(), used = new Set();
  let leafVisits = 0, splitVisits = 0, minMargin = Infinity, previous = -1;
  for (const [word, root] of roots) {
    validateWord(word, population);
    requireValid(word > previous, 'root order');
    previous = word;
    const leftLow = word | 0, leftHigh = Math.floor(word / 2**32);
    function check(id, yl, yh, nl, nh) {
      requireValid(Number.isInteger(id) && id >= 0 && id < nodes.length, 'invalid child index');
      reached.add(id);
      const node = nodes[id];
      if (node.length === 1) {
        const score = scores[node[0]];
        requireValid(!!score, 'missing geometric dual');
        used.add(node[0]);
        const margin = dot(score.selectedLeft, leftLow, leftHigh) +
          dot(score.fixedTrue, yl, yh) + dot(score.fixedFalse, nl, nh) - score.threshold;
        requireValid(margin > 0, 'geometric inequality failed at word ' + word + ' leaf ' + id);
        minMargin = Math.min(minMargin, margin);
        leafVisits++;
        return;
      }
      const [site, on, off] = node;
      requireValid(node.length === 3 && Number.isInteger(site) && 0 <= site && site < 45 &&
        on < id && off < id, 'invalid postorder split');
      const bit = 1 << (site % 32);
      const lo = site < 32 ? bit : 0, hi = site < 32 ? 0 : bit;
      requireValid((((yl | nl) & lo) | ((yh | nh) & hi)) === 0, 'repeated physical split');
      splitVisits++;
      check(on, yl | lo, yh | hi, nl, nh);
      check(off, yl, yh, nl | lo, nh | hi);
    }
    check(root, 0, 0, 0, 0);
  }
  requireValid(reached.size === nodes.length && used.size === duals.length, 'unreferenced certificate');
  requireValid(leafVisits === roots.length + splitVisits, 'incomplete binary proof');
  return {profiles: roots.length, nodes: leafVisits + splitVisits, leaves: leafVisits,
    distinctNodes: nodes.length, distinctDuals: duals.length, minimumStrictMargin: minMargin};
}

export {indexTrees, replayIndex};

const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const read = name => readFileSync(new URL(name, import.meta.url));

function reproducePilot() {
  const records = read('compressed21.jsonl').toString('utf8').trim().split('\n').map(JSON.parse);
  const archive = JSON.parse(read('dual-domains-receipt.json'));
  assert.equal(sha(read('compressed21.jsonl')), archive.compressed_sha256);
  const assignment = read('dual-domains-assignment.txt');
  assert.equal(sha(assignment), archive.assignment_sha256);
  const expanded = assignment.toString('utf8').trim().split('\n').map(line => {
    const [word, index] = line.split(' ').map(Number);
    return [word, records[index][1]];
  });
  const block = indexTrees(expanded, 21), replay = replayIndex(block);
  const expected = JSON.parse(read('indexed21-pilot.json'));
  assert.deepEqual(replay, expected.summary);
  for (const field of ['profiles', 'nodes', 'leaves']) {
    assert.equal(replay[field], archive.independent_physical_replay[field]);
  }
  assert.equal(JSON.stringify(expanded).length, expected.expanded);
  assert.equal(JSON.stringify(block).length, expected.indexed);
  function reject(edit) {
    const copy = structuredClone(block);
    edit(copy);
    assert.throws(() => replayIndex(copy));
  }
  reject(copy => { copy.duals[0][0] = -1; });
  reject(copy => { copy.duals[0][1] = [[0, -1]]; });
  reject(copy => { copy.duals[0] = [1, []]; });
  reject(copy => { const i = copy.nodes.findIndex(n => n.length === 3); copy.nodes[i][1] = i; });
  reject(copy => { copy.roots[0][1] = copy.nodes.length; });
  reject(copy => { copy.roots[0][0] = 2**21-1; });
  console.log(JSON.stringify({pilot: replay, rejected_mutations: 6}));
}

async function catalogueLane(source, target, laneNumber) {
  const fleet = JSON.parse(read('../erasures/progress21/all-35-hosted.json'));
  const meta = fleet.records.find(r => r.population === 21 && r.lane === laneNumber);
  assert(meta && meta.run === String(fleet.run) && meta.worker === fleet.source);
  assert.equal(statSync(source).size, meta.bytes);
  const streamHash = createHash('sha256'), proofHash = createHash('sha256');
  const stream = createReadStream(source);
  stream.on('data', bytes => streamHash.update(bytes));
  const plain = stream.pipe(createGunzip());
  stream.on('error', error => plain.destroy(error));
  plain.on('data', bytes => proofHash.update(bytes));
  const lines = createInterface({input: plain, crlfDelay: Infinity});
  const totals = {profiles:0, nodes:0, leaves:0, distinctNodes:0, distinctDuals:0};
  const ranges = [], masksHash = createHash('sha256');
  let pending = [], page = [], first = meta.first, previous = -1;
  let partCount = 0, minimumStrictMargin = Infinity;
  mkdirSync(target, {recursive:true});
  function finishPage() {
    if (!page.length) return;
    const body = Buffer.from(page.join('\n')+'\n');
    const gz = gzipSync(body, {level:3});
    const name = 'range-'+String(first).padStart(7,'0')+'.jsonl.gz';
    const dest = join(target, name);
    writeFileSync(dest, gz, {flag:'wx'});
    assert(gunzipSync(readFileSync(dest)).equals(body));
    ranges.push({first, stop:first+partCount, file:basename(dest), bytes:gz.length,
      sha256:sha(gz), uncompressed_sha256:sha(body), blocks:page.length});
    first += partCount;
    page = [];
    partCount = 0;
  }
  function finishBlock() {
    if (!pending.length) return;
    const block = indexTrees(pending, 21), encoded = JSON.stringify(block);
    // Independently re-read the serialized certificate before sealing any archive.
    const result = replayIndex(JSON.parse(encoded));
    for (const key of Object.keys(totals)) totals[key] += result[key];
    minimumStrictMargin = Math.min(minimumStrictMargin, result.minimumStrictMargin);
    page.push(encoded);
    partCount += pending.length;
    pending = [];
    if (page.length === 16) finishPage();
  }
  for await (const line of lines) {
    const record = JSON.parse(line);
    assert(Array.isArray(record) && record.length === 2 && record[0] > previous);
    previous = record[0];
    const encoded = Buffer.alloc(8);
    encoded.writeBigUInt64LE(BigInt(previous));
    masksHash.update(encoded);
    pending.push(record);
    if (pending.length === 256) finishBlock();
  }
  finishBlock();
  finishPage();
  assert.equal(streamHash.digest('hex'), meta.archive_sha256);
  assert.equal(proofHash.digest('hex'), meta.proof_sha256);
  assert.equal(first, meta.stop);
  assert.equal(totals.profiles, meta.checked);
  assert.equal(totals.nodes, meta.nodes);
  assert.equal(totals.leaves, meta.leaves);
  const receipt = {source:fleet.source, original_run:fleet.run, original_artifact:meta.artifact,
    runner_source:process.env.GITHUB_SHA, runner_id:process.env.GITHUB_RUN_ID,
    population:21, lane:laneNumber, first:meta.first, stop:meta.stop, ranges, totals,
    minimumStrictMargin, mask_segment_sha256:masksHash.digest('hex'),
    original_archive_sha256:meta.archive_sha256, original_proof_sha256:meta.proof_sha256,
    ordinary_kernel_verified:false};
  writeFileSync(join(target,'lane-'+String(laneNumber).padStart(2,'0')+'.json'), JSON.stringify(receipt,null,2)+'\n');
  console.log(JSON.stringify({lane:laneNumber, ...totals, minimumStrictMargin, file_count:ranges.length}));
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.length === 3 && process.argv[2] === 'pilot') reproducePilot();
  else if (process.argv.length === 6 && process.argv[2] === 'lane')
    await catalogueLane(process.argv[3], process.argv[4], Number(process.argv[5]));
  else throw Error('expected pilot or lane ORIGINAL.gz OUTPUT_DIRECTORY INDEX');
}
