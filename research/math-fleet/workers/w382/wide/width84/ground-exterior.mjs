import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {maskCapacities} from '../../census/catalogue_search.mjs';

const reference = JSON.parse(readFileSync(new URL('ground-exterior.json', import.meta.url), 'utf8'));
const cap = maskCapacities(20);
const full = (1n << 90n) - 1n;

function population(word) {
  let total = 0;
  while (word) {
    word &= word - 1n;
    total++;
  }
  return total;
}

function slice(word, start, width) {
  return (word >> BigInt(start)) & ((1n << BigInt(width)) - 1n);
}

function forbidden(word) {
  let mask = 0n;
  for (let d = 1n; d <= 29n; d++) {
    const r1 = word >> d, r2 = r1 >> d, r3 = r2 >> d;
    const l1 = word << d, l2 = l1 << d, l3 = l2 << d;
    mask |= (r1 & r2 & r3) | (l1 & r1 & r2) | (l2 & l1 & r1) | (l3 & l2 & l1);
  }
  return mask;
}

function free(word, width) {
  for (let d = 1n; 3n*d < BigInt(width); d++) {
    if (word & (word>>d) & (word>>(2n*d)) & (word>>(3n*d))) return false;
  }
  return true;
}

function blockUpper(required, possible, start, width) {
  const yes = slice(required, start, width);
  const pool = slice(possible, start, width);
  return Math.min(cap[Number(pool)], population(yes) + cap[Number(pool & ~yes)]);
}

function feasible(required, possible) {
  if ((required & possible) !== required) return false;
  if (population(slice(required, 0, 45)) > 21 || population(slice(required, 45, 45)) > 20) return false;
  const left = population(slice(possible, 0, 6)) +
    blockUpper(required, possible, 6, 20) + blockUpper(required, possible, 26, 19);
  const right = blockUpper(required, possible, 45, 20) + blockUpper(required, possible, 65, 19) +
    population(slice(possible, 84, 6));
  return left >= 21 && right >= 20;
}

function replay(required, possible) {
  let nodes = 0, forks = 0;
  function visit(yes, pool, site) {
    nodes++;
    if (!feasible(yes, pool)) return true;
    while (site < 84) {
      const bit = 1n << BigInt(site);
      if ((pool & bit) && !(yes & bit)) break;
      site++;
    }
    if (site === 84) return false;
    forks++;
    const bit = 1n << BigInt(site), next = yes | bit;
    return visit(yes, pool & ~bit, site+1) && visit(next, pool & ~forbidden(next), site+1);
  }
  const closed = visit(required, possible, 6);
  return {closed, nodes, forks};
}

let words = 0, insertions = 0, blocked = 0;
for (let w = 0n; w < (1n<<16n); w++) {
  if (!free(w,16)) continue;
  words++;
  const mask = forbidden(w);
  for (let j = 0n; j < 16n; j++) {
    const bit = 1n << j;
    assert.equal(Boolean(mask & bit), !free(w|bit,16));
    insertions++;
    if (mask & bit) blocked++;
  }
}
assert.deepEqual({width:16,free_words:words,tested_insertions:insertions,forbidden_insertions:blocked},
                 reference.propagation_fixture);

for (const row of reference.rows) {
  const req = BigInt(row.required), off = BigInt(row.absent);
  const left = BigInt(row.left_completion), right = BigInt(row.right_completion);
  const joined = left | (right << 45n);
  assert.ok(left < 2n**45n && right < 2n**45n && free(left,45) && free(right,45));
  assert.equal(population(left),21);
  assert.equal(population(right),20);
  assert.equal(joined & req,req);
  assert.equal(joined & off,0n);
  const possible = full & ~off & ~forbidden(req);
  assert.equal(possible,BigInt(row.pruned));
  assert.deepEqual(replay(req,possible), {closed:true,nodes:row.nodes,forks:row.forks});
}
console.log(JSON.stringify({words,insertions,blocked,physical_exclusions:reference.rows.length}));
