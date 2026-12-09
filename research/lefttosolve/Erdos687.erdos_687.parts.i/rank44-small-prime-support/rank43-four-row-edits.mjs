import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

function popcount(mask) {
  let count = 0;
  while (mask) {
    mask &= mask - 1n;
    count++;
  }
  return count;
}

function primeList(top) {
  const primes = [];
  for (let p = 3; p <= top; p += 2) {
    if (primes.every(q => q*q > p || p % q !== 0)) primes.push(p);
  }
  return primes;
}

function optionsForHoles(holes, available) {
  const options = [];
  for (const p of available) {
    const buckets = new Map();
    for (const [index, position] of holes.entries()) {
      const residue = ((position % p) + p) % p;
      buckets.set(residue, (buckets.get(residue) ?? 0n) | (1n << BigInt(index)));
    }
    const masks = [...buckets.values()].filter(mask => popcount(mask) >= 2);
    masks.sort((a, b) => popcount(b) - popcount(a));
    if (masks.length) options.push({p, masks, maximum: popcount(masks[0])});
  }
  return options.sort((a, b) => b.maximum - a.maximum || a.p - b.p);
}

function exactSearch(holes, options, initialBudget = 5) {
  let nodes = 0;
  function visit(uncovered, stock, budget, index) {
    nodes++;
    if (stock <= budget) return true;
    if (budget === 0 || index === options.length) return false;
    const gains = options.slice(index).map(({masks}) => {
      let best = 0;
      for (const mask of masks) best = Math.max(best, popcount(mask & uncovered));
      return Math.max(0, best - 1);
    }).sort((a, b) => b - a);
    const saving = gains.slice(0, budget).reduce((sum, gain) => sum + gain, 0);
    if (stock - budget > saving) return false;

    for (const mask of options[index].masks) {
      const covered = popcount(mask & uncovered);
      if (covered >= 2 && visit(uncovered & ~mask, stock - covered, budget - 1, index + 1)) return true;
    }
    return visit(uncovered, stock, budget, index + 1);
  }
  const found = visit((1n << BigInt(holes.length)) - 1n, holes.length, initialBudget, 0);
  return {nodes, found};
}

function checkOffset(base, offset, from = 0, through = Infinity, width = 308) {
  const primes = primeList(width - 1);
  const positions = Array.from({length:width}, (_, index) => offset + index);
  const owners = positions.map(position => base.reduce((mask, [p, r], row) => {
    return ((position % p) + p) % p === r ? mask | (1n << BigInt(row)) : mask;
  }, 0n));
  let nodes = 0, count = 0, index = 0;
  for (let a = 0; a < base.length; a++) {
    for (let b = a + 1; b < base.length; b++) {
      for (let c = b + 1; c < base.length; c++) {
        for (let d = c + 1; d < base.length; d++) {
          if (index++ < from || index > through) continue;
          const released = new Set([a, b, c, d]);
          const mask = [...released].reduce((v, r) => v | (1n << BigInt(r)), 0n);
          const holes = positions.filter((position, j) => !(owners[j] & ~mask));
          const fixed = new Set(base.filter((row, i) => !released.has(i)).map(([p]) => p));
          const options = optionsForHoles(holes, primes.filter(p => !fixed.has(p)));
          const result = exactSearch(holes, options);
          if (result.found) throw Error('cover at offset '+offset+' after releasing '+[a,b,c,d]);
          nodes += result.nodes;
          count++;
        }
      }
    }
  }
  return {offset, count, nodes};
}

const cert = JSON.parse(readFileSync(new URL('./rank43-four-row-edits.json',import.meta.url),'utf8'));
const mod = (n,p) => ((n%p)+p)%p;
const half = rows => rows.filter(([p])=>p!==2).map(([p,r])=>[p,mod(-r*((p+1)/2),p)]);
const base = half(cert.old_orientations[0]);
assert.deepEqual(base,cert.half_index_rows);
assert.deepEqual(half(cert.old_orientations[1]),base.map(([p,r])=>[p,mod(305-r,p)]));
assert.equal(base.length,42);
for (let h=1;h<=304;h++) assert(base.some(([p,r])=>h%p===r));
assert(base.every(([p,r])=>r!==0 && 305%p!==r));
const results = cert.new_window_offsets.map(offset=>checkOffset(base,offset));
assert.deepEqual(results,cert.results);
assert.equal(results.reduce((sum,r)=>sum+r.count,0),cert.total_cases);
assert.equal(results.reduce((sum,r)=>sum+r.nodes,0),cert.total_search_nodes);
console.log(JSON.stringify(results));

const reversed = half(cert.old_orientations[0].map(([p,r]) => [p,r+1]));
assert.deepEqual(reversed,cert.reversed_parity.original_odd_rows);
for (const packet of cert.reversed_parity.sets) {
  const holes = Array.from({length:308}, (_,i)=>i+packet.offset)
    .filter(h => reversed.every(([p,r]) => mod(h,p) !== r));
  assert.deepEqual(holes,packet.holes);
  const witness = packet.twelve_row_witness;
  assert.equal(new Set(witness.map(([p]) => p)).size,12);
  assert(witness.every(([p,r]) => primeList(307).includes(p) && r>=0 && r<p));
  assert(holes.every(h=>witness.some(([p,r])=>mod(h,p)===r)));
  assert.deepEqual(exactSearch(holes,optionsForHoles(holes,primeList(307)),11),
    {nodes:packet.negative_eleven_nodes, found:false});
}

const frontier = cert.sharp_frontier;
const sharp = [-1,0,1].map(offset=>checkOffset(base,offset,0,Infinity,306));
assert.deepEqual(sharp,frontier.actual);
assert.equal(sharp.reduce((v,r)=>v+r.nodes,0),frontier.total_nodes);
const entireOldInterior = Array.from({length:305},(_,i)=>i).filter(h=>reversed.every(([p,r])=>h%p!==r));
assert.equal(entireOldInterior.length,frontier.opposite_core_holes);
assert.deepEqual(exactSearch(entireOldInterior,optionsForHoles(entireOldInterior,primeList(307)),11),
  {nodes:frontier.opposite_core_lower_nodes,found:false});
assert(entireOldInterior.every(h=>cert.reversed_parity.sets[0].twelve_row_witness.some(([p,r])=>mod(h,p)===r)));
