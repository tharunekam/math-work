/** Recheck the sharp nine-site family in physical coordinates. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {makeCapacity23, searchBoundary} from '../boundary-kernel.mjs';
import {maskCapacities, checkMaskCapacities} from '../../../census/catalogue_search.mjs';

const read = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const result = JSON.parse(read('extremizers.json'));
const alternative = process.argv.includes('--alternative');
const cap = alternative ? makeCapacity23() : maskCapacities(20);
if (!alternative) checkMaskCapacities(20, cap);
const physicalWord = (sites, reflect) => sites.reduce(
  (word, i) => word | (1n << BigInt(reflect ? 89-i : i)), 0n);
const checked = [];
for (const expected of result.additional_exterior_55_59.attainer_enumerations) {
  const {left, right} = expected;
  const reflect = left < 20 || (alternative && left === 20);
  const a = reflect ? 59 : 55, b = reflect ? 55 : 59;
  const words = [];
  const row = searchBoundary(cap, a, b, reflect ? right : left, reflect ? left : right,
    !alternative, Infinity, sites => words.push(String(physicalWord(sites, reflect))));
  assert.ok(row.complete);
  const original = result.witnesses.filter(w => w.left_code === 55 && w.left === left).map(w => w.word);
  assert.deepEqual(words.sort(), original.sort());
  if (!alternative) assert.equal(row.nodes, expected.nodes);
  checked.push({left, right, branches: row.nodes, solutions: words.length});
}
for (const input of result.additional_exterior_55_59.complete_upper_frontier) {
  const q = searchBoundary(cap, input.a, input.b, input.leftTarget, input.rightTarget, !alternative);
  assert.ok(q.complete && q.found === null);
  if (!alternative) assert.equal(q.nodes, input.nodes);
}
const progressions = [];
for (let d=1; 3*d<90; d++) for (let a=0; a+3*d<90; a++) {
  const sites = [a,a+d,a+2*d,a+3*d];
  progressions.push({a,d,sites,mask:physicalWord(sites,false)});
}
assert.equal(progressions.length,1305);
const insertionFile = read('single-insertions.tsv');
assert.equal(createHash('sha256').update(insertionFile).digest('hex'),
  result.single_site_insertions.raw_first_obstructions_sha256);
const insertions = insertionFile.trimEnd().split('\n').slice(1);
assert.equal(insertions.length,result.witnesses.length);
let blocked = 0;
const all = new Set();
for (const [k,entry] of result.witnesses.entries()) {
  const w = BigInt(entry.word);
  const occupied = Array.from({length:90},(_,i)=>i).filter(i=>(w & (1n<<BigInt(i))) !== 0n);
  assert.equal(occupied.length,40);
  assert.equal(occupied.filter(i=>i<45).length,entry.left);
  assert.ok(result.seed_sites.every(i=>occupied.includes(i)));
  assert.ok(progressions.every(p=>(w&p.mask)!==p.mask));
  const [word,pairs] = insertions[k].split('\t');
  assert.equal(word,entry.word);
  const recorded = pairs.split(' ');
  let j=0;
  for (let i=0;i<90;i++) if (!occupied.includes(i)) {
    const after = w|(1n<<BigInt(i));
    const p = progressions.find(p=>(after&p.mask)===p.mask);
    assert.ok(p && p.sites.includes(i));
    assert.equal(recorded[j++],p.a+','+p.d);
  }
  assert.equal(j,recorded.length);
  blocked+=j;
  for (const member of [word,String(physicalWord(occupied,true))]) {
    assert.ok(!all.has(member));
    all.add(member);
  }
}
assert.equal(blocked,7800);
assert.equal(all.size,312);
console.log(JSON.stringify({alternative,checked,blocked,including_reflection:all.size}));
