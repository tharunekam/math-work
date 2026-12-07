import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function population(mask) {
  let size = 0;
  while (mask) {
    mask &= mask - 1n;
    size++;
  }
  return size;
}

const fullHalf = (1n << 45n) - 1n;
const bits = Array.from({length:45}, (_,i) => 1n << BigInt(i));
const indices = new Map(bits.map((bit,i) => [bit,i]));

function positions(mask) {
  const result = [];
  while (mask) {
    result.push(indices.get(mask & -mask));
    mask &= mask - 1n;
  }
  return result;
}

function forbiddenSets(left) {
  const unique = new Set();
  for (let step = 1; 3*step < 90; step++) {
    for (let start = 0; start+3*step < 90; start++) {
      let lower = 0n;
      let upper = 0n;
      for (let term = 0; term < 4; term++) {
        const j = start+term*step;
        if (j < 45) lower |= bits[j];
        else upper |= bits[j-45];
      }
      if ((lower & left) !== lower) continue;
      assert.ok(upper, 'fixed half already contains a progression');
      unique.add(upper);
    }
  }
  const sorted = [...unique].sort((a,b) => population(a)-population(b) || (a<b ? -1 : 1));
  const minimal = [];
  for (const mask of sorted) {
    if (!minimal.some(subset => (mask & subset) === subset)) minimal.push(mask);
  }
  return minimal;
}

function search(left, excluded, target, serialize = false) {
  const answers = [];
  let nodes = 0;
  function visit(selected, available, constraints) {
    nodes++;
    const possible = selected | available;
    let forcedOff = 0n;
    const residual = [];
    for (const edge of constraints) {
      if (edge & ~possible) continue;
      const open = edge & ~selected;
      assert.ok(open, 'selected coordinates violate an active constraint');
      if ((open & (open-1n)) === 0n) forcedOff |= open;
      else residual.push([edge,open]);
    }
    available &= ~forcedOff;
    const room = selected | available;
    const active = [];
    const bySize = [[],[],[],[],[]];
    const scores = new Uint32Array(45);
    for (const [edge,open] of residual) {
      if (open & forcedOff) continue;
      active.push(edge);
      const size = population(open);
      bySize[size].push(open);
      for (const j of positions(open)) scores[j] += size === 2 ? 36 : size === 3 ? 6 : 1;
    }
    const disjoint = [];
    let used = 0n;
    for (let size = 2; size <= 4; size++) {
      for (const group of bySize[size]) {
        if (group & used) continue;
        used |= group;
        disjoint.push(group);
      }
    }
    if (population(room)-disjoint.length < target) {
      if (!serialize) return;
      const groups = disjoint.map(g=>'['+positions(g).map(j=>45+j).join(',')+']');
      return '(.cap '+(left | (room << 45n))+' ['+groups.join(',')+'])';
    }
    if (population(selected) === target) {
      answers.push(Number(selected));
      if (serialize) return '(.hit '+(left | (selected << 45n))+')';
      return;
    }
    const candidates = positions(available);
    assert.ok(candidates.length);
    let pivot = candidates[0];
    for (const j of candidates) if (scores[j] > scores[pivot]) pivot=j;
    const rest = available ^ bits[pivot];
    const absent = visit(selected,rest,active);
    const present = visit(selected | bits[pivot],rest,active);
    if (serialize) return '(.fork '+(45+pivot)+' '+absent+' '+present+')';
  }
  const tree = visit(0n,fullHalf,excluded);
  return {answers,nodes,tree};
}

const read = name => readFileSync(new URL(name,import.meta.url),'utf8');
const records = JSON.parse(read('sharp-capacities.json')).rows;
for (const row of records) {
  const left = BigInt(row.left);
  const constraints = forbiddenSets(left);
  const upper = search(left,constraints,20,true);
  assert.equal(upper.answers.length,0);
  if (process.argv.includes('--trees')) {
    const raw = read(row.module+'.lean');
    const line = raw.match(new RegExp('^private def tree'+row.left+' : Cert := (.+)$','m'));
    assert.equal(line[1],upper.tree);
  }
  for (let k=19; k >= row.opposite_max; k--) {
    const found=search(left,constraints,k);
    assert.equal(found.answers.length,k===row.opposite_max ? row.attaining : 0);
    if (k===row.opposite_max) assert.equal(found.answers[0],row.first);
    if (k===19) assert.deepEqual(found.answers,row.opposites19);
  }
}
console.log(JSON.stringify({sharp_capacities:records.length,all_witnesses_reproduced:true}));
