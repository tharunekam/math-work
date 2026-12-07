import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { replayFast } from './physical.mjs';

const read = (name) => readFileSync(new URL(name, import.meta.url), 'utf8');

function evaluate(tree, value) {
  while (Array.isArray(tree)) {
    const [pivot, left, right] = tree;
    tree = value < pivot ? left : right;
  }
  return tree;
}

function parseTree(body) {
  const lines = (body + '  else 0\n').trim().split('\n').map(line => line.trim());
  let cursor = 0;
  function expression() {
    const line = lines[cursor++];
    if (/^(?:0|0x[0-9a-f]+)$/.test(line)) return BigInt(line);
    const test = line.match(/^if i < (\d+) then$/);
    if (!test) throw Error('Malformed limb condition: ' + line);
    const left = expression();
    const delimiter = lines[cursor++];
    if (delimiter === 'else 0') return [Number(test[1]), left, 0n];
    if (delimiter !== 'else') throw Error('Malformed limb branch: ' + delimiter);
    return [Number(test[1]), left, expression()];
  }
  const tree = expression();
  if (cursor !== lines.length) throw Error('Trailing limb branch');
  return tree;
}

export function literalBytes(source, sizes) {
  const start = source.indexOf('namespace W402.BlockNumbers\n');
  const stop = source.indexOf('private theorem p0 : Covered', start);
  if (start < 0 || stop < start) throw Error('Missing numerical proof');
  const region = source.slice(start, stop);
  const pattern = /^noncomputable def (\w+) \(i : Nat\) : Nat :=\n([\s\S]*?)^  else 0\n/gm;
  const out = {};
  for (const [,name,body] of region.matchAll(pattern)) {
    if (!Object.hasOwn(sizes, name)) continue;
    if (Object.hasOwn(out, name)) throw Error('Duplicate table: ' + name);
    const length = sizes[name];
    const tree = parseTree(body);
    const limbs = Math.ceil(length / 1024);
    if (tree[0] !== limbs) throw Error('Incorrect limb count: ' + name);
    const bytes = [];
    for (let i = 0; i < limbs; i++) {
      let value = evaluate(tree, i);
      for (let j = 0; j < 1024; j++) {
        const byte = Number(value & 255n);
        if (1024*i+j < length) bytes.push(byte);
        else if (byte !== 0) throw Error('Nonzero final padding');
        value >>= 8n;
      }
      if (value !== 0n) throw Error('Oversized limb');
    }
    if (evaluate(tree, limbs) !== 0n || evaluate(tree, limbs+1) !== 0n)
      throw Error('Invalid out-of-range limb');
    out[name] = bytes;
  }
  if (Object.keys(out).length !== Object.keys(sizes).length) throw Error('Missing byte table');
  return out;
}

function getBits(data, offset, width) {
  let result = 0;
  for (let i = 0; i < width; i++) {
    result += ((data[(offset+i) >>> 3] >>> ((offset+i) & 7)) & 1) * 2**i;
  }
  return result;
}

function exchange(bits, mask, distance) {
  const toggles = (bits ^ (bits >> distance)) & mask;
  return bits ^ toggles ^ (toggles << distance);
}

function boardBits(rows) {
  return rows.reduce((bits,row,i) => bits | (BigInt(row) << BigInt(22*i)), 0n);
}

export function checkCandidate(source, sizes) {
  const data = literalBytes(source, sizes);
  const constant = (regex) => BigInt('0x' + source.match(regex)[1]);
  const triangle = constant(/def decodeStep[\s\S]*?let hi := \(0x([0-9a-f]+) >>>/);
  const tagLookup = source.match(/let tag := if index=31[\s\S]*?\(0x([0-9a-f]+) >>>/)[1];
  const column = constant(/def columns \(a : Nat\) : Nat := 0x([0-9a-f]+)/);
  const squareDefinition = source.match(/def squareMask : Nat → Nat[\s\S]*?  \| _ => 0/)[0];
  const squares = [...squareDefinition.matchAll(/^\s*\| (\d+) => (0x[0-9a-f]+)/gm)].map(m => BigInt(m[2]));
  if (squares.length !== 22) throw Error('Incomplete square-mask table');
  const checks = {embeddings:0, swap_applications:0, marked:0, reversed:0, checked_directed_edges:0, max_swaps:0};
  function embedding(small, large, id) {
    const order = small.length;
    if (order < 2 || order > large.length || large.length >= 22) throw Error('Graph order');
    if (!Number.isSafeInteger(id) || id < 0 || 19*(id+1) > 8*data.entries.length)
      throw Error('Embedding ID outside the transposition dictionary');
    const header = getBits(data.entries, 19*id, 19);
    const start = header >>> 5;
    const length = header & 31;
    let bits = boardBits(small);
    let edges = bits;
    let domain = (1n << BigInt(order)) - 1n;
    let marks = [0,1];
    if ((bits & squares[order]) !== bits || start+length > data.swaps.length)
      throw Error('Invalid source shape or word interval');
    for (let j = 0; j < length; j++) {
      const code = data.swaps[start+j];
      const hi = Number((triangle >> BigInt(5*code)) & 31n);
      const lo = code - hi*(hi-1)/2;
      if (lo < 0 || lo >= hi || hi >= 22) throw Error('Invalid transposition');
      const distance = BigInt(hi-lo);
      bits = exchange(bits,column << BigInt(lo),distance);
      bits = exchange(bits,4194303n << BigInt(22*lo),22n*distance);
      domain = exchange(domain,1n << BigInt(lo),distance);
      marks = marks.map(i => i === lo ? hi : i === hi ? lo : i);
    }
    if ((domain >> BigInt(large.length)) !== 0n || (bits & boardBits(large)) !== bits || marks[0]+marks[1] !== 1)
      throw Error('Rejected physical graph containment');
    checks.embeddings++;
    checks[marks[0] === 0 ? 'marked' : 'reversed']++;
    checks.swap_applications += length;
    checks.max_swaps = Math.max(checks.max_swaps,length);
    while (edges !== 0n) {
      edges &= edges-1n;
      checks.checked_directed_edges++;
    }
  }
  const traversal = replayFast(data,1063,{tagLookup},{embedding});
  delete traversal.positiveEdges;
  return {tables:sizes,checks,traversal};
}

export function run() {
  const receipt = JSON.parse(read('source.json'));
  const source = read('candidate.lean');
  if (createHash('sha256').update(source).digest('hex') !== receipt.source_sha256) throw Error('Candidate SHA-256');
  const actual = checkCandidate(source, receipt.decoders);
  if (JSON.stringify(actual) !== JSON.stringify(receipt.independent_replay)) throw Error('Replay receipt mismatch');
  console.log(JSON.stringify(actual));
}
