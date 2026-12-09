import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
const input = read('../finite-six-square-checkpoints/certificate.json');
const expected = read('certificate.json');

function buildConflictGraph(certificate) {
  const { prefix, prime, generator, cutoff, multiplier, translation } = certificate;
  const size = prime - 1;
  const modulus = prime * size;
  const diameter = prefix.at(-1) - prefix[0];
  const differences = new Uint8Array((diameter >> 3) + 1);
  for (let i = 0; i < prefix.length; i++) {
    for (let j = 0; j < i; j++) {
      const delta = prefix[i] - prefix[j];
      const flag = 1 << (delta & 7);
      assert.equal(differences[delta >> 3] & flag, 0);
      differences[delta >> 3] |= flag;
    }
  }

  const pointsByIndex = new Float64Array(size);
  const sortedIndices = new Int32Array(size);
  for (let index = 0, power = 1; index < size; index++, power = power * generator % prime) {
    const digit = ((index - power) % size + size) % size;
    const label = power + prime * digit;
    pointsByIndex[index] = cutoff - modulus + 1 + (multiplier * label + translation) % modulus;
    sortedIndices[index] = index;
  }
  sortedIndices.sort((a, b) => pointsByIndex[a] - pointsByIndex[b]);
  const points = Float64Array.from(sortedIndices, i => pointsByIndex[i]);

  function visitEdges(visit) {
    for (let right = 0, left = 0; right < size; right++) {
      while (points[right] - points[left] > diameter) left++;
      for (let i = left; i < right; i++) {
        const delta = points[right] - points[i];
        if ((differences[delta >> 3] >> (delta & 7)) & 1) visit(right, i);
      }
    }
  }
  const offsets = new Int32Array(size + 1);
  visitEdges((a, b) => { offsets[a + 1]++; offsets[b + 1]++; });
  for (let i = 0; i < size; i++) offsets[i + 1] += offsets[i];
  const neighbors = new Int32Array(offsets[size]);
  const next = new Int32Array(offsets);
  visitEdges((a, b) => { neighbors[next[a]++] = b; neighbors[next[b]++] = a; });
  return { size, sortedIndices, offsets, neighbors };
}

const { size, sortedIndices, offsets, neighbors } = buildConflictGraph(input);
const chosen = new Uint8Array(size);
const blockedBy = new Uint8Array(size);
const ownerXor = new Int32Array(size);
const around = vertex => neighbors.subarray(offsets[vertex], offsets[vertex + 1]);
let cardinality = 0;
let rngState = 104729;

function select(vertex) {
  assert(!chosen[vertex] && !blockedBy[vertex]);
  chosen[vertex] = 1;
  cardinality++;
  for (const neighbor of around(vertex)) {
    blockedBy[neighbor]++;
    ownerXor[neighbor] ^= vertex;
  }
}
function remove(vertex) {
  assert(chosen[vertex]);
  chosen[vertex] = 0;
  cardinality--;
  for (const neighbor of around(vertex)) {
    blockedBy[neighbor]--;
    ownerXor[neighbor] ^= vertex;
  }
}
function fill(vertices) {
  for (const v of vertices) if (!chosen[v] && !blockedBy[v]) select(v);
}
function maximize() {
  for (let v = 0; v < size; v++) if (!chosen[v] && !blockedBy[v]) select(v);
}

const oldMask = Buffer.from(input.selected_index_bits_le_hex, 'hex');
for (let v = 0; v < size; v++) {
  const i = sortedIndices[v];
  if ((oldMask[i >> 3] >> (i & 7)) & 1) select(v);
}
maximize();

function oneForTwo(reverse) {
  let improvements = 0;
  for (let i = 0; i < size; i++) {
    const v = reverse ? size - 1 - i : i;
    if (!chosen[v]) continue;
    const freed = Array.from(around(v)).filter(u => blockedBy[u] === 1);
    let found;
    for (let a = 0; a < freed.length && !found; a++) {
      for (let b = a + 1; b < freed.length; b++) {
        if (!around(freed[a]).includes(freed[b])) { found = [freed[a], freed[b]]; break; }
      }
    }
    if (found) { remove(v); fill(found); fill(freed); improvements++; }
  }
  return improvements;
}

function twoForThree(reverse) {
  let improvements = 0;
  for (let i = 0; i < size; i++) {
    const v = reverse ? size - 1 - i : i;
    if (chosen[v] || blockedBy[v] !== 2) continue;
    const a = around(v).find(u => chosen[u]);
    const b = ownerXor[v] ^ a;
    const freed = Array.from(around(a)).filter(u =>
      blockedBy[u] === 1 || (blockedBy[u] === 2 && ownerXor[u] === (a ^ b)));
    for (const u of around(b)) if (blockedBy[u] === 1) freed.push(u);
    let found;
    for (let x = 0; x < freed.length && !found; x++) {
      for (let y = x + 1; y < freed.length && !found; y++) {
        if (around(freed[x]).includes(freed[y])) continue;
        for (let z = y + 1; z < freed.length; z++) {
          if (!around(freed[x]).includes(freed[z]) && !around(freed[y]).includes(freed[z])) {
            found = [freed[x], freed[y], freed[z]];
            break;
          }
        }
      }
    }
    if (found) { remove(a); remove(b); fill(found); fill(freed); improvements++; }
  }
  return improvements;
}

function exchange(attempts) {
  for (let i = 0; i < attempts; i++) {
    rngState = (Math.imul(rngState, 1664525) + 1013904223) >>> 0;
    const v = rngState % size;
    if (chosen[v] || blockedBy[v] !== 1) continue;
    const old = ownerXor[v];
    remove(old);
    select(v);
    fill(around(old));
  }
}

const trace = [cardinality];
assert.equal(oneForTwo(false), 0);
for (let round = 0; round < 7; round++) {
  const first = twoForThree(Boolean(round % 2));
  const second = oneForTwo(!Boolean(round % 2));
  maximize();
  trace.push(cardinality);
  if (!first && !second) break;
}
for (let round = 0; round < 25 && cardinality + input.prefix.length < 50000; round++) {
  exchange(50000);
  oneForTwo(Boolean(round % 2));
  twoForThree(!Boolean(round % 2));
  maximize();
  trace.push(cardinality);
}

const result = Buffer.alloc(oldMask.length);
for (let v = 0; v < size; v++) {
  if (!chosen[v]) continue;
  assert.equal(blockedBy[v], 0);
  const i = sortedIndices[v];
  result[i >> 3] |= 1 << (i & 7);
}
assert.equal(result.toString('hex'), expected.selected_index_bits_le_hex);
console.log(JSON.stringify({ edges: neighbors.length / 2, upperCardinalities: trace }));
